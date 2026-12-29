module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Reference.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Gap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound at every radius for the magnetic reference

Read the exact covariance in the original probe unit. A translated
copy at distance eight divided by the scale gives the required lower
bound on the radial form by two-ball positivity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open MeasureTheory Critical Critical.Interaction QFTInfra.Foundation Scaling
open NonGaussian Collision Equator.Rigid
open Stress.Multiple.Expansion.Window (placeTest)
open Stress (ConformalLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p ψ : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {c : Spacing}

private theorem magnetic_translated (μ : FieldLaw 2) (c : Spacing) (Δ : ℝ) (q : Point 2)
    (ψ : RealTest) :
    Row.pair (μ.map fun ω => c.val • ω) (magnetic ψ) ((magnetic ψ).translate Δ q) =
      c.val ^ 2 * windowPair μ 0 ψ (placeTest Δ unit q ψ) := by
  let g := placeTest Δ unit q ψ
  change windowPair (μ.map fun ω => c.val • ω) 0 ψ g = c.val^2 * windowPair μ 0 ψ g
  simpa only [mixedMoment,windowPair,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one] using mixedMoment_map_smul μ c.val ![componentTest 0 ψ,componentTest 0 g]

theorem magnetic_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hc : ConformalLaw μ Δ)
    (hs : Scales μ Δ) (hπ : Positive (μ.map fun ω => c.val • ω) Δ)
    (hψ : Pack.Probe (μ.map fun ω => c.val • ω) ψ) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : Spacing, s.val ≤ 1 →
      d * s.val ^ (2 * Δ) ≤ form (μ.map fun ω => c.val • ω) Δ s
        ((magnetic ψ).anchor Δ) ((magnetic ψ).anchor Δ) := by
  obtain ⟨η,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨hl,_,hC,_⟩ := hg.calibrated hν hS hp hμ hs
  have hΔ : 0 ≤ Δ := by linarith only [hl,hg.gap]
  have hm : 0 < ∫ x, ψ x := integral_pos_of_integrable_nonneg_ne_zero
    ψ.continuous ψ.integrable hψ.nonneg hψ.positive.ne'
  let d := c.val ^ 2 * (line μ 1 * ((18 : ℝ) ^ (-2 * Δ) * ((∫ x, ψ x) * ∫ x, ψ x)))
  refine ⟨d,?_,fun s hr => ?_⟩
  · exact mul_pos (sq_pos_of_pos c.property) (mul_pos hC
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hm hm)))
  let q := (8 / s.val) • corner
  have hq : ‖q‖ = 8 / s.val := by
    unfold q
    rw [norm_smul,norm_corner,Real.norm_of_nonneg
      (div_nonneg (by norm_num) s.property.le),mul_one]
  have hd : 8 ≤ s.val * ‖q‖ := by
    rw [hq,mul_div_cancel₀ _ s.property.ne']
  have hu := hπ.cell_abs (conformal_map hc c.val) (magnetic_cell hψ)
    (magnetic_square hν hS hp hμ c ψ) hr hd
  refine le_trans ?_ ((le_abs_self _).trans hu)
  rw [magnetic_translated]
  obtain ⟨hi,he⟩ := hg.first_pair hν hS hp hμ hC
    (line_of_scales hν hS hp hμ hs) ψ (placeTest Δ unit q ψ)
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (magnetic_integral hψ hΔ hr hq hi) hC.le)
    (sq_nonneg c.val))
  unfold d
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
