-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SpanningCurves.Proofs.NewtonStrip

/-! # Growing the triangle from a single point on the outer edge

Keep one side on the outer edge, and extend either of the two
remaining sides. A blocked endpoint in one direction is an occupied
endpoint in the other, so it is always possible to grow.
-/

@[expose] public section
namespace SpanningCurves.LP

variable {q : Grid} {a b n : ℤ}

private theorem Full.swap (hf : Full n q a b) : Full n (reflect q) b a :=
  fun i j hi hj hij => hf j i hj hi ((add_comm j i).le.trans hij)

private theorem choose_side (ho : Optimal n q) (hf : Full n q a b)
    (ha : 0 < a) (hb : 0 ≤ b)
    (hstart : ∃ j, b ≤ j ∧ (a-1)+j ≤ n ∧ q (a-1) j ≠ 0) :
    (0 < a ∧ Full n q (a-1) b) ∨ (0 < b ∧ Full n q a (b-1)) := by
  by_cases hend : q (a-1) b ≠ 0 ∨ q a (b-1) = 0
  · exact Or.inl ⟨ha,ho.strip (by omega) hb (by simpa using hf) hstart (by simpa using hend)⟩
  have hcorner : q a (b-1) ≠ 0 := fun he => hend (.inr he)
  have ⟨_,hb',hbound⟩ := ho.1 _ _ hcorner
  have hnext : Full n (reflect q) (b-1) a :=
    ho.swap.strip hb' ha.le (by simpa using hf.swap)
      ⟨a,le_rfl,by omega,hcorner⟩ (.inl hcorner)
  exact Or.inr ⟨by omega,hnext.swap⟩

/-- In an extension with the fewest holes, every position is occupied. -/
private theorem fill_entire {r : Grid} (seed : Seed n q a b) (hk : Preserves q r)
    (ho : Optimal n r) : Full n r 0 0 := by
  obtain ⟨ha,hb,hab,hne,front⟩ := seed
  have grow (k : ℕ) (u v : ℤ) (hu : 0 ≤ u) (hu' : u ≤ a) (hv : 0 ≤ v) (hv' : v ≤ b)
      (hs : u+v = k) (hf : Full n r u v) : Full n r 0 0 := by
    induction k generalizing u v with
    | zero =>
      obtain rfl : u = 0 := by omega
      obtain rfl : v = 0 := by omega
      exact hf
    | succ k ih =>
      have step : (0 < u ∧ Full n r (u-1) v) ∨ (0 < v ∧ Full n r u (v-1)) := by
        rcases front u v hu hu' hv hv' (by omega) with
          ⟨hpos,j,hj,hbnd,hz⟩ | ⟨hpos,i,hi,hbnd,hz⟩
        · exact choose_side ho hf hpos hv ⟨j,hj,hbnd,(hk _ _ hz).trans_ne hz⟩
        · have hstart : ∃ j, u ≤ j ∧ (v-1)+j ≤ n ∧ reflect r (v-1) j ≠ 0 :=
            ⟨i,hi,by omega,(hk _ _ hz).trans_ne hz⟩
          rcases choose_side ho.swap hf.swap hpos hu hstart with ⟨hp,ht⟩ | ⟨hp,ht⟩
          · exact .inr ⟨hp,ht.swap⟩
          · exact .inl ⟨hp,ht.swap⟩
      rcases step with ⟨hp,ht⟩ | ⟨hp,ht⟩
      · exact ih (u-1) v (by omega) (by omega) hv hv' (by omega) ht
      · exact ih u (v-1) hu hu' (by omega) (by omega) (by omega) ht
  apply grow (a+b).toNat a b ha le_rfl hb le_rfl (by omega)
  intro i j hi hj hij
  obtain rfl : i = a := by omega
  obtain rfl : j = b := by omega
  exact (hk _ _ hne).trans_ne hne

theorem extend_grid (n : ℕ) (q : Grid) (inside : Inside (n : ℤ) q) {a b : ℤ}
    (seed : Seed (n : ℤ) q a b) :
    ∃ r, Inside (n : ℤ) r ∧ Full (n : ℤ) r 0 0 ∧ nodes (n : ℤ) r ≤ nodes (n : ℤ) q := by
  obtain ⟨r,hkeep,hle,ho⟩ := exists_optimal inside
  exact ⟨r,ho.1,fill_entire seed hkeep ho,hle⟩

end SpanningCurves.LP
