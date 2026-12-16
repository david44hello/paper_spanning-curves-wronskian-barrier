-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Defs.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Incidence of merged rows and columns

Count zeros in two ways. When five rows remain, every row and every
column has exactly two zeros. Distinct rows cannot share two zeros,
so these incidences form a single cycle. -/

@[expose] public section
namespace SpanningCurves.OrderArray
open Finset

variable {m : ℕ}

/-- Double counting bounds the number of merged rows and forces equality
in all the incidence inequalities when there are five rows. -/
theorem count_zeros (M : OrderArray (Fin m) 4)
    (hrow : ∀ i, 2 ≤ (univ.filter fun j => M.ord i j = 0).card)
    (hcol : ∀ j, (univ.filter fun i => M.ord i j = 0).card ≤ 2) :
    m ≤ 5 ∧ (m = 5 →
      (∀ i, (univ.filter fun j => M.ord i j = 0).card = 2) ∧
      (∀ j, (univ.filter fun i => M.ord i j = 0).card = 2)) := by
  have count : ∑ i, (univ.filter fun j => M.ord i j = 0).card =
      ∑ j, (univ.filter fun i => M.ord i j = 0).card := by
    simp_rw [card_filter]
    exact sum_comm
  have hlo := sum_le_sum (s := univ) fun i _ => hrow i
  have hhi := sum_le_sum (s := univ) fun j _ => hcol j
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hlo hhi
  refine ⟨by omega, fun hm => ⟨fun i => ?_, fun j => ?_⟩⟩
  · apply (hrow i).antisymm'
    by_contra! h
    have hlt := sum_lt_sum (s := univ) (fun i _ => hrow i) ⟨i,mem_univ _,h⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hlt
    omega
  · apply (hcol j).antisymm
    by_contra! h
    have hlt := sum_lt_sum (s := univ) (fun i _ => hcol i) ⟨j,mem_univ _,h⟩
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hlt
    omega

variable (M : OrderArray (Fin 5) 4)

def Edge (r a b : Fin 5) : Prop := ∀ i, M.ord r i = 0 ↔ i = a ∨ i = b

def Five (a b c d e : Fin 5) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

theorem Five.cover {a b c d e : Fin 5} (h : Five a b c d e) :
    ({a,b,c,d,e} : Finset (Fin 5)) = univ := by
  obtain ⟨hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde⟩ := h
  apply eq_univ_of_card
  simp [hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde]

def Corner (a b c : Fin 5) : Prop :=
  a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ∃ s t, s ≠ t ∧ M.Edge s b c ∧ M.Edge t a b

structure Incidence : Prop where
  rows : ∀ i, (univ.filter fun j => M.ord i j = 0).card = 2
  cols : ∀ j, (univ.filter fun i => M.ord i j = 0).card = 2
  sep : ∀ i j, i ≠ j → ∀ a b, a ≠ b →
    M.ord i a = 0 → M.ord i b = 0 → M.ord j a = 0 → M.ord j b = 0 → False

variable {M}

private theorem other {f : Fin 5 → ℕ} {a : Fin 5}
    (hc : (univ.filter fun i => f i = 0).card = 2) (ha : f a = 0) :
    ∃ b, a ≠ b ∧ ∀ i, f i = 0 ↔ i = a ∨ i = b := by
  obtain ⟨u,v,huv,h⟩ := card_eq_two.mp hc
  have he (i) : f i = 0 ↔ i = u ∨ i = v := by
    simpa using (show i ∈ univ.filter (fun i => f i = 0) ↔ i ∈ ({u,v} : Finset _) by rw [h])
  rcases (he a).mp ha with rfl | rfl
  · exact ⟨v,huv,he⟩
  · exact ⟨u,huv.symm,fun i => (he i).trans or_comm⟩

theorem Incidence.corner {M : OrderArray (Fin 5) 4} (h : M.Incidence) :
    ∃ a b c, M.Corner a b c := by
  obtain ⟨s,t,hst,hs⟩ := card_eq_two.mp (h.cols 0)
  have hz : M.ord s 0 = 0 ∧ M.ord t 0 = 0 := by
    constructor
    · have hi : s ∈ univ.filter (fun i => M.ord i 0 = 0) := by rw [hs]; simp
      exact (mem_filter.mp hi).2
    · have hi : t ∈ univ.filter (fun i => M.ord i 0 = 0) := by rw [hs]; simp
      exact (mem_filter.mp hi).2
  obtain ⟨c,hc,he⟩ := other (h.rows s) hz.1
  obtain ⟨a,ha,hf⟩ := other (h.rows t) hz.2
  refine ⟨a,0,c,ha.symm,hc,?_,s,t,hst,he,fun i => (hf i).trans or_comm⟩
  intro heq
  subst c
  exact h.sep s t hst 0 a ha hz.1 ((he a).mpr (.inr rfl)) hz.2 ((hf a).mpr (.inr rfl))

private theorem remaining {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d e, Five a b c d e := by
  have hc : (({a,b,c} : Finset (Fin 5))ᶜ).card = 2 := by
    rw [card_compl, (card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩)]
    rfl
  obtain ⟨d,e,hde,h⟩ := card_eq_two.mp hc
  have hd : d ∈ ({a,b,c} : Finset (Fin 5))ᶜ := by rw [h]; simp
  have he : e ∈ ({a,b,c} : Finset (Fin 5))ᶜ := by rw [h]; simp
  simp only [mem_compl, mem_insert, mem_singleton] at hd he
  exact ⟨d,e,hab,hac,fun eq => hd (.inl eq.symm),fun eq => he (.inl eq.symm),
    hbc,fun eq => hd (.inr (.inl eq.symm)),fun eq => he (.inr (.inl eq.symm)),
    fun eq => hd (.inr (.inr eq.symm)),fun eq => he (.inr (.inr eq.symm)),hde⟩

private theorem Incidence.noTriangle (h : M.Incidence) {a b c s t p : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hst : s ≠ t) (hsp : s ≠ p) (htp : t ≠ p)
    (hs : M.Edge s b c) (ht : M.Edge t a b) (hp : M.Edge p c a) : False := by
  obtain ⟨d,e,hfive⟩ := remaining hab hac hbc
  let left := ({s,t,p} : Finset (Fin 5))ᶜ
  have hc : left.card = 2 := by
    unfold left
    rw [card_compl, card_eq_three.mpr ⟨s,t,p,hst,hsp,htp,rfl⟩]
    rfl
  have full (v : Fin 5) (hav : a ≠ v) (hbv : b ≠ v) (hcv : c ≠ v) :
      univ.filter (fun i => M.ord i v = 0) = left := by
    refine eq_of_subset_of_card_le ?_ (by rw [h.cols,hc])
    intro i hi
    have hz := (mem_filter.mp hi).2
    simp only [left, mem_compl, mem_insert, mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact ((hs v).mp hz).elim (Ne.symm hbv) (Ne.symm hcv)
    · exact ((ht v).mp hz).elim (Ne.symm hav) (Ne.symm hbv)
    · exact ((hp v).mp hz).elim (Ne.symm hcv) (Ne.symm hav)
  obtain ⟨_,_,had,hae,_,hbd,hbe,hcd,hce,hde⟩ := hfive
  obtain ⟨i,j,hij,hl⟩ := card_eq_two.mp hc
  have hd := (full d had hbd hcd).trans hl
  have he := (full e hae hbe hce).trans hl
  have hz (u v : Fin 5) (hu : u ∈ ({i,j} : Finset _))
      (hv : univ.filter (fun r => M.ord r v = 0) = {i,j}) : M.ord u v = 0 := by
    have hin : u ∈ univ.filter (fun r => M.ord r v = 0) := by rw [hv]; exact hu
    exact (mem_filter.mp hin).2
  exact h.sep i j hij d e hde (hz i d (by simp) hd) (hz i e (by simp) he)
    (hz j d (by simp) hd) (hz j e (by simp) he)

theorem Edge.flip {r a b} (h : M.Edge r a b) : M.Edge r b a :=
  fun i => (h i).trans or_comm

private theorem Incidence.extend (h : M.Incidence) {a b c s t : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hst : s ≠ t)
    (hs : M.Edge s b c) (ht : M.Edge t a b) :
    ∃ p d, s ≠ p ∧ t ≠ p ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ M.Edge p c d := by
  have hsc := (hs c).mpr (.inr rfl)
  obtain ⟨p,hsp,hp⟩ := other (h.cols c) hsc
  have hpc := (hp p).mpr (.inr rfl)
  obtain ⟨d,hcd,hd⟩ := other (h.rows p) hpc
  have htp : t ≠ p := by
    intro heq
    subst p
    exact ((ht c).mp hpc).elim hac.symm hbc.symm
  have had : a ≠ d := by
    intro heq
    subst d
    exact h.noTriangle hab hac hbc hst hsp htp hs ht hd
  have hbd : b ≠ d := by
    intro heq
    subst d
    exact h.sep s p hsp b c hbc ((hs b).mpr (.inl rfl)) hsc ((hd b).mpr (.inr rfl)) hpc
  exact ⟨p,d,hsp,htp,had,hbd,hcd,hd⟩

private theorem last_index {a b c d : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e, Five a b c d e := by
  have hc : (({a,b,c,d} : Finset (Fin 5))ᶜ).card = 1 := by
    simp [card_compl,hab,hac,had,hbc,hbd,hcd]
  obtain ⟨e,he⟩ := card_pos.mp (by rw [hc]; decide : 0 < (({a,b,c,d} : Finset (Fin 5))ᶜ).card)
  simp only [mem_compl, mem_insert, mem_singleton] at he
  exact ⟨e,hab,hac,had,fun eq => he (.inl eq.symm),hbc,hbd,fun eq => he (.inr (.inl eq.symm)),
    hcd,fun eq => he (.inr (.inr (.inl eq.symm))),fun eq => he (.inr (.inr (.inr eq.symm)))⟩

private theorem Incidence.saturated (h : M.Incidence) {a s t q : Fin 5}
    (hst : s ≠ t) (hsq : s ≠ q) (htq : t ≠ q)
    (hs : M.ord s a = 0) (ht : M.ord t a = 0) : M.ord q a ≠ 0 := by
  intro hq
  have hc : 2 < (univ.filter fun i => M.ord i a = 0).card :=
    two_lt_card_iff.mpr ⟨s,t,q,by simp [hs],by simp [ht],by simp [hq],hst,hsq,htq⟩
  rw [h.cols] at hc
  exact lt_irrefl _ hc

/-- Every corner extends to the whole pentagon. -/
theorem Incidence.cycle (h : M.Incidence) {a b c : Fin 5} (hc : M.Corner a b c) :
    ∃ d e s t p r q, Five a b c d e ∧ Five s t p r q ∧ M.Edge s b c ∧ M.Edge t a b ∧
      M.Edge p c d ∧ M.Edge r e a ∧ M.Edge q d e := by
  obtain ⟨hab,hbc,hac,s,t,hst,hs,ht⟩ := hc
  obtain ⟨p,d,hsp,htp,had,hbd,hcd,hp⟩ := h.extend hab hac hbc hst hs ht
  obtain ⟨r,e,htr,hsr,hce,hbe,hae,hr⟩ :=
    h.extend hbc.symm hac.symm hab.symm hst.symm ht.flip hs.flip
  have hpr : p ≠ r := by
    intro heq
    subst r
    exact ((hr c).mp ((hp c).mpr (.inl rfl))).elim hac.symm hce
  obtain ⟨q,hrows⟩ := last_index hst hsp hsr htp htr hpr
  obtain ⟨_,_,_,hsq,_,_,htq,_,hpq,hrq⟩ := hrows
  have hde : d ≠ e := by
    intro heq
    subst e
    obtain ⟨v,_,_,_,hav,_,_,hbv,_,hcv,hdv⟩ := last_index hab hac had hbc hbd hcd
    have sub : univ.filter (fun i => M.ord i v = 0) ⊆ ({q} : Finset _) := by
      intro i hi
      have hz := (mem_filter.mp hi).2
      have hi' := mem_univ i
      rw [← (Five.cover (a := s) (b := t) (c := p) (d := r) (e := q)
        ⟨hst,hsp,hsr,hsq,htp,htr,htq,hpr,hpq,hrq⟩)] at hi'
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (((hs v).mp hz).elim hbv.symm hcv.symm)
      · exact False.elim (((ht v).mp hz).elim hav.symm hbv.symm)
      · exact False.elim (((hp v).mp hz).elim hcv.symm hdv.symm)
      · exact False.elim (((hr v).mp hz).elim hav.symm hdv.symm)
      · simp
    have hle := card_le_card sub
    rw [h.cols,card_singleton] at hle
    omega
  have hcols : Five a b c d e := ⟨hab,hac,had,hae,hbc,hbd,hbe,hcd,hce,hde⟩
  have hnA := h.saturated htr htq hrq ((ht a).mpr (.inl rfl)) ((hr a).mpr (.inl rfl))
  have hnB := h.saturated hst hsq htq ((hs b).mpr (.inl rfl)) ((ht b).mpr (.inr rfl))
  have hnC := h.saturated hsp hsq hpq ((hs c).mpr (.inr rfl)) ((hp c).mpr (.inl rfl))
  have heq : univ.filter (fun i => M.ord q i = 0) = {d,e} := by
    refine eq_of_subset_of_card_le ?_ (by rw [h.rows, card_eq_two.mpr ⟨d,e,hde,rfl⟩])
    intro i hi
    have hz := (mem_filter.mp hi).2
    have hi' := mem_univ i
    rw [← hcols.cover] at hi'
    simp only [mem_insert] at hi'
    rcases hi' with rfl|rfl|rfl|hi'
    · exact (hnA hz).elim
    · exact (hnB hz).elim
    · exact (hnC hz).elim
    · exact mem_insert.mpr hi'
  refine ⟨d,e,s,t,p,r,q,hcols,⟨hst,hsp,hsr,hsq,htp,htr,htq,hpr,hpq,hrq⟩,hs,ht,hp,hr.flip,?_⟩
  intro i
  simpa using (show i ∈ univ.filter (fun i => M.ord q i = 0) ↔ i ∈ ({d,e} : Finset _) by rw [heq])

end SpanningCurves.OrderArray
