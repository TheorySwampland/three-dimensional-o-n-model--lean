module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Line
import Mathlib.Tactic.Linarith

/-! A fixed continuous local function bounds a step in a large box
up to the large values of the amplitude tolls on the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

variable {β t T : ℝ} {a : Site → ℝ} {x : Site} {Λ : Finset Site} {n d : ℕ}

theorem clip_le_t (t a : ℝ) : clip t a ≤ t := by
  have h := Real.log_le_log (Real.exp_pos (-t)) (le_max_right a (Real.exp (-t)))
  rw [Real.log_exp] at h
  exact neg_le.mp h

theorem clip_le_log {r : ℝ} (hr : 0 < r) (t : ℝ) : clip t r ≤ -Real.log r :=
  neg_le_neg (Real.log_le_log hr (le_max_left _ _))

/-- The comparison uses a fixed region translated to the start of the step.
Only this term is passed to the limit under empirical laws. -/
theorem price_le (hβ : 0 < β) (ha : IsInner a) (hT : 0 ≤ T) (t : ℝ) (hd : d ≤ n)
    (k : Fin 3) (hx : x ∈ box (3*n)) (hΛ : move x Λ ⊆ box (5*n)) :
    price β t n a x (x + Pi.single k (d:ℤ)) ≤
      clipped β (bondCost β * d + 2 * ((d + 1) * T)) Λ (fun y => a (x + y)) 0
        (Pi.single k (d:ℤ)) + 2*T +
      2 * ∑ i ∈ Finset.range (d + 1), max (toll a (x + Pi.single k (i:ℤ)) - T) 0 := by
  set L := bondCost β * d + 2 * ((d + 1) * T)
  let z : Site := Pi.single k (d:ℤ)
  have hmono : freeBox β Λ (fun y => a (x + y)) 0 z ≤ freeBox β (box (5*n)) a x (x + z) := by
    rw [← freeBox_move, add_zero]
    exact freeBox_mono hβ.le ha.nonneg hΛ _ _
  let E (i : ℕ) := max (toll a (x + Pi.single k (i:ℤ)) - T) 0
  let S := ∑ i ∈ Finset.range (d + 1), E i
  have hE (i : ℕ) (hi : i ≤ d) : toll a (x + Pi.single k (i:ℤ)) ≤ T + S := by
    have hi' : E i ≤ S :=
      Finset.single_le_sum (f := E) (fun _ _ => le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    exact sub_le_iff_le_add'.mp ((le_max_left _ _).trans hi')
  have hx' : clip t (a x) ≤ toll a x := clip_le_log (ha x).1 t
  have hz' : clip t (a (x+z)) ≤ toll a (x+z) := clip_le_log (ha _).1 t
  change clipped β t (box (5*n)) a x (x+z) + clip t (a x) + clip t (a (x+z)) ≤
    clipped β L Λ (fun y => a (x+y)) 0 z + 2*T + 2*S
  rcases le_total (freeBox β (box (5*n)) a x (x+z)) (Real.exp (-L)) with hlo | hhi
  · have he : clipped β L Λ (fun y => a (x+y)) 0 z = L := by
      rw [clipped, max_eq_right (hmono.trans hlo), Real.log_exp, neg_neg]
    have ⟨hpos,hline⟩ := freeBox_line hβ ha (x := x) (Λ := box (5*n)) k d
      (fun _ hi => (end_mem (hi.trans hd) k hx).2)
    have hc : clipped β t (box (5*n)) a x (x+z) ≤ -Real.log (freeBox β (box (5*n)) a x (x+z)) :=
      clip_le_log hpos t
    have hsum : Stem.segment a x k d - (d + 1)*T ≤ S := by
      have hsum' : Stem.segment a x k d - (d + 1)*T =
          ∑ i ∈ Finset.range (d + 1), (toll a (x + Pi.single k (i:ℤ)) - T) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Stem.segment]
        push_cast
        rfl
      rw [hsum']
      exact Finset.sum_le_sum fun _ _ => le_max_left _ _
    rw [he]
    dsimp only [L,z] at *
    linarith only [hline,hc,hx',hz',hsum,hT]
  · have hc : clipped β t (box (5*n)) a x (x+z) ≤ clipped β L Λ (fun y => a (x+y)) 0 z :=
      neg_le_neg (Real.log_le_log (lt_max_of_lt_right (Real.exp_pos _))
        ((max_le hmono hhi).trans (le_max_left _ _)))
    have hu := hE 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,Pi.single_zero,add_zero] at hu
    have hv : toll a (x+z) ≤ T + S := hE _ le_rfl
    linarith only [hc,hx',hz',hu,hv]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
