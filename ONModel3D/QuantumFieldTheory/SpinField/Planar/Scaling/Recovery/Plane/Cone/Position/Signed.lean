module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Lipschitz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split an even signed displacement into the two orientations of
each coordinate and telescope their smoothed differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time

private theorem split_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B H : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) :
    ‖(1-A*B)*H‖ ≤ ‖(1-A)*H‖ + ‖(1-B)*H‖ := by
  have he : (1-A*B)*H = (1-A)*H + A*((1-B)*H) := by
    rw [← mul_assoc,← add_mul,mul_sub,mul_one,sub_add_sub_cancel]
  rw [he]
  have hb : ‖A*((1-B)*H)‖ ≤ ‖(1-B)*H‖ :=
    (norm_mul_le A ((1-B)*H)).trans (mul_le_of_le_one_left (norm_nonneg ((1-B)*H)) hA)
  exact (norm_add_le ((1-A)*H) (A*((1-B)*H))).trans (add_le_add le_rfl hb)

private theorem natPart_le (x : ℤ) : (x.toNat:ℝ) ≤ |(x:ℝ)| := by
  by_cases hx : 0 ≤ x
  · rw [← Int.cast_natCast x.toNat, Int.toNat_of_nonneg hx]
    exact le_abs_self _
  · rw [Int.toNat_of_nonpos (le_of_not_ge hx),Nat.cast_zero]
    exact abs_nonneg _

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem motion_lipschitz {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    {d : ℕ → Sweep.Site} (hd : ∀ᶠ n in U, ∀ i, |(d n i:ℝ)| ≤ C * Real.exp (t n)) :
    ‖(1-motion hν U ((2:ℕ) • d)) * Ray.smooth hν U (Light.Plane.count t s)‖ ≤
      1048576 * C / s := by
  let part (i : Fin 2) (b : Bool) (n : ℕ) := if b then (d n i).toNat else (-d n i).toNat
  let shift (i : Fin 2) (b : Bool) (n : ℕ) := offset2 i b (part i b n)
  let H := Ray.smooth hν U (Light.Plane.count t s)
  have hdecomp : (2:ℕ) • d = (shift 0 true+shift 0 false)+(shift 1 true+shift 1 false) := by
    rw [two_nsmul]
    funext n i
    have h (j : Fin 2) : d n j+d n j = 2*((d n j).toNat:ℤ) + -(2*((-d n j).toNat:ℤ)) := by
      linarith only [Int.toNat_sub_toNat_neg (d n j)]
    fin_cases i
    · simpa [shift,part,offset2] using h 0
    · simpa [shift,part,offset2] using h 1
  have haxis (i : Fin 2) (b : Bool) :
      ‖(1-motion hν U (shift i b))*H‖ ≤ 262144 * C / s := by
    change ‖(1-motion hν U (fun n => offset2 i b (part i b n)))*H‖ ≤ _
    rw [motion_axis]
    apply Ray.move_lipschitz hν i b ht hs hc
    filter_upwards [hd] with n hn
    cases b
    · exact (natPart_le (-d n i)).trans (by simpa only [Int.cast_neg,abs_neg] using hn i)
    · exact (natPart_le (d n i)).trans (hn i)
  have hsplit (a b : ℕ → Sweep.Site) :
      ‖(1-motion hν U (a+b))*H‖ ≤ ‖(1-motion hν U a)*H‖ + ‖(1-motion hν U b)*H‖ := by
    rw [motion_add]
    exact split_norm _ _ _ (motion_norm hν U a)
  let hpair (i : Fin 2) := (hsplit (shift i true) (shift i false)).trans
    (add_le_add (haxis i true) (haxis i false))
  change ‖(1-motion hν U ((2:ℕ) • d))*H‖ ≤ _
  rw [hdecomp]
  exact (((hsplit _ _).trans (add_le_add (hpair 0) (hpair 1))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
