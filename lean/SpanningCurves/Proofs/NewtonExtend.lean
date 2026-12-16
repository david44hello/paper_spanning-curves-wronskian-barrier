-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.NewtonGrid
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! # Extending a Newton diagram

Among extensions that never increase the number of nodes, choose one
with the fewest empty sites. Reflecting the grid preserves this property. -/

@[expose] public section
namespace SpanningCurves.LP
open Finset

def Preserves (q r : Grid) : Prop := ∀ i j, q i j ≠ 0 → r i j = q i j

def Optimal (n : ℤ) (q : Grid) : Prop :=
  Inside n q ∧ ∀ r : Grid, Inside n r → Preserves q r → nodes n r ≤ nodes n q →
    ∀ i j, q i j = 0 → r i j = 0

private noncomputable def holes (n : ℤ) (q : Grid) : Finset (ℤ × ℤ) := by
  classical
  exact (triangle n).filter fun p => q p.1 p.2 = 0

theorem exists_optimal {n : ℤ} {q : Grid} (hq : Inside n q) :
    ∃ r, Preserves q r ∧ nodes n r ≤ nodes n q ∧ Optimal n r := by
  classical
  let P := fun m : ℕ => ∃ r : Grid, Inside n r ∧ Preserves q r ∧
    nodes n r ≤ nodes n q ∧ (holes n r).card = m
  have hex : ∃ m, P m := ⟨_,q,hq,fun _ _ _ => rfl,le_rfl,rfl⟩
  obtain ⟨r,hr,keep,nr,hmin⟩ := Nat.find_spec hex
  refine ⟨r,keep,nr,hr,?_⟩
  intro s hs preserve ns i j hij
  by_contra hn
  have stable : Preserves q s := by
    intro a b h
    have eq := keep a b h
    exact (preserve a b (eq.trans_ne h)).trans eq
  have sub : holes n s ⊆ holes n r := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,h0⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hx,?_⟩
    by_contra h
    exact (preserve x y h).trans_ne h h0
  have hstrict : holes n s ⊂ holes n r := by
    refine ⟨sub,fun h => ?_⟩
    have hp : (i,j) ∈ holes n r := mem_filter.mpr ⟨mem_triangle.mpr (hs _ _ hn),hij⟩
    exact hn (mem_filter.mp (h hp)).2
  have smaller := card_lt_card hstrict
  rw [hmin] at smaller
  exact (Nat.find_min hex smaller) ⟨s,hs,stable,ns.trans nr,rfl⟩

def reflect (q : Grid) : Grid := fun i j => q j i

theorem reflect_inside {n : ℤ} {q : Grid} (hi : Inside n q) : Inside n (reflect q) := by
  intro i j h
  have ⟨hj,hi',hs⟩ := hi j i h
  exact ⟨hi',hj,(add_comm i j).le.trans hs⟩

theorem reflect_nodes (n : ℤ) (q : Grid) : nodes n (reflect q) = nodes n q := by
  classical
  have hiff (i j : ℤ) : Node (reflect q) i j ↔ Node q j i := by
    simp only [Node, reflect]
    tauto
  unfold nodes
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap)
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · rintro ⟨i,j⟩ h
    simpa only [mem_filter, mem_triangle, Prod.swap_prod_mk, hiff,
      add_comm, and_assoc, and_comm, and_left_comm] using h
  · rintro ⟨i,j⟩ h
    simpa only [mem_filter, mem_triangle, Prod.swap_prod_mk, hiff,
      add_comm, and_assoc, and_comm, and_left_comm] using h

theorem Optimal.swap {n : ℤ} {q : Grid} (ho : Optimal n q) : Optimal n (reflect q) := by
  refine ⟨reflect_inside ho.1,?_⟩
  intro r hr keep hcnt i j h
  have hle : nodes n (reflect r) ≤ nodes n q := by
    rw [reflect_nodes]
    rwa [reflect_nodes] at hcnt
  exact ho.2 (reflect r) (reflect_inside hr) (fun a b => keep b a) hle j i h

/-- With existing nonzero entries fixed, any new node has to be
supported entirely on a previously empty triple. -/
theorem Node.old {q r : Grid} {i j : ℤ} (h : Node r i j) (hk : Preserves q r)
    (hn : ¬ Node q i j) : q i j = 0 ∧ q (i-1) j = 0 ∧ q i (j-1) = 0 := by
  have nonneg (x y) (h : 0 ≤ r x y) : 0 ≤ q x y := by
    by_cases hz : q x y = 0
    · exact hz.ge
    rwa [← hk x y hz]
  have nonpos (x y) (h : r x y ≤ 0) : q x y ≤ 0 := by
    by_cases hz : q x y = 0
    · exact hz.le
    rwa [← hk x y hz]
  by_contra! hem
  apply hn
  refine ⟨?_,?_⟩
  · by_contra! hnone
    exact hem hnone.1 hnone.2.1 hnone.2.2
  · rcases h.2 with ⟨hu,hv,hw⟩ | ⟨hu,hv,hw⟩
    · exact Or.inl ⟨nonneg _ _ hu,nonneg _ _ hv,nonneg _ _ hw⟩
    · exact Or.inr ⟨nonpos _ _ hu,nonpos _ _ hv,nonpos _ _ hw⟩

theorem Node.compatible {q : Grid} {i j : ℤ} (h : Node q i j)
    (ht : q i j = -q i (j-1)) : q i j = 0 := by
  rcases h.2 with ⟨hu,_,hw⟩ | ⟨hu,_,hw⟩ <;> linarith

/-- At most one new position can be a node. If it is new, an old
one is lost, so counting the two finite sets gives the desired bound. -/
theorem nodes_exchange {n : ℤ} {q r : Grid} (x y : ℤ)
    (honly : ∀ i j, Node r i j → ¬ Node q i j → i = x ∧ j = y)
    (hremove : Node r x y → ¬ Node q x y →
      ∃ i j, (i,j) ∈ triangle (n+1) ∧ Node q i j ∧ ¬ Node r i j) :
    nodes n r ≤ nodes n q := by
  classical
  let S (p : Grid) := (triangle (n+1)).filter fun z => Node p z.1 z.2
  change (S r).card ≤ (S q).card
  by_cases sub : S r ⊆ S q
  · exact card_le_card sub
  obtain ⟨⟨a,b⟩,ha,hb⟩ := not_subset.mp sub
  obtain ⟨ht,hr⟩ := mem_filter.mp ha
  have hqn : ¬ Node q a b := fun h => hb (mem_filter.mpr ⟨ht,h⟩)
  obtain ⟨rfl,rfl⟩ := honly a b hr hqn
  obtain ⟨i,j,ht',hq',hr'⟩ := hremove hr hqn
  have hsup : S r ⊆ insert (a,b) ((S q).erase (i,j)) := by
    rintro ⟨u,v⟩ h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    by_cases hu : Node q u v
    · refine mem_insert_of_mem (mem_erase.mpr ⟨?_,mem_filter.mpr ⟨h₁,hu⟩⟩)
      intro heq
      cases heq
      exact hr' h₂
    · exact mem_insert.mpr (.inl (Prod.ext (honly u v h₂ hu).1 (honly u v h₂ hu).2))
  have hin : (i,j) ∈ S q := mem_filter.mpr ⟨ht',hq'⟩
  exact (card_le_card hsup).trans ((card_insert_le _ _).trans_eq (card_erase_add_one hin))

end SpanningCurves.LP
