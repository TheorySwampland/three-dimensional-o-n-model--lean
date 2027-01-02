module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Pick.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Pair

/-! Extract an arbitrary low coefficient of the full finite observable from interior samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Perturb.Pick (extract_total monomial)
open Actual.Overlap.Interpolation (price)

theorem Fits.sample (h : Fits k m F f) (hd : d ≤ k) (hm : d ≤ m) (a : ℝ) :
    extract m d (fun t => f (a*t)) = a^d * coeff d F := by
  obtain ⟨p,hp,hu,hv⟩ := h
  have he (t : ℝ) : f (a*t) = ∑ j ∈ range (m+1), (t*a)^j • p.coeff j := by
    rw [← hv,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    exact sum_congr rfl fun _ _ => by rw [smul_eq_mul,mul_comm t,mul_comm]
  rw [funext he,extract_total,hu d hd,sum_eq_single_of_mem d (mem_range_succ_iff.mpr hm)]
  · rw [monomial hm,ite_eq_left rfl,smul_eq_mul]
  intro j hj hj'
  rw [monomial (mem_range_succ_iff.mp hj),ite_eq_right hj']

theorem Fits.estimate (h : Fits k (m^2) F f) (h' : Fits k (m^2) G g)
    (hd : d ≤ k) (hm : d ≤ m^2) {a δ ε : ℝ} (ha : 0 < a)
    (hs : ∀ j : ℕ, j ≤ m^2 → |f (a*j)-g (a*j)| ≤ δ)
    (hp : Overlap.Interpolation.price m d * δ ≤ a^d * ε) : |coeff d (F-G)| ≤ ε := by
  have he := (h.sub h').sample hd hm a
  refine le_of_mul_le_mul_left (le_trans ?_ hp) (pow_pos ha d)
  rw [← abs_of_pos (pow_pos ha _),← abs_mul,← he,extract,Overlap.Interpolation.price,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
  rw [smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hs j (mem_range_succ_iff.mp hj)) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
