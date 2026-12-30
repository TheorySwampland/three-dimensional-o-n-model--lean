module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Taylor
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The reading of a translated magnetic probe by a fixed vector has a uniform
quadratic remainder in all directions. The translations act by holomorphic
contractions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter Metric Set QFTInfra.Foundation
open Critical.Rotation (physical physical_diff physical_bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateTubeMargin)
open scoped InnerProductSpace

/-- A probe moved by a small vector. -/
def moved (p : Probe) (d : Point 2) (hd : ∀ i, 0 < p.position i 0 + d 0) : Probe :=
  ⟨p.n,p.label,fun k => p.position k + d,hd,fun _ _ h => p.positive.2 (add_right_cancel h)⟩

/-- Complex coordinates of a real vector. -/
def complexify : Point 2 →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

theorem complexify_apply (d : Point 2) (k : Fin 3) : complexify d k = (d k : ℂ) := rfl

theorem complexify_norm (d : Point 2) : ‖complexify d‖ = ‖d‖ := by
  simp only [Pi.norm_def,complexify_apply,Complex.nnNorm_real]

private def lift (R : ℝ) (z : Fin 3 → ℂ) : Fin 3 → ℂ := complexify ((8*R) • Rotation.axis 0) + z

private theorem lift_margin {R : ℝ} {z : Fin 3 → ℂ} (hz : ‖z‖ < 2*R) :
    0 < coordinateTubeMargin 0 (lift R z) := by
  have h (k : Fin 3) : ‖z k‖ < 2*R := (norm_le_pi_norm z k).trans_lt hz
  have h₁ (k : Fin 3) : |(z k).im| < 2*R := (Complex.abs_im_le_norm _).trans_lt (h k)
  have h₂ := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (h 0))).1
  rw [coordinateTubeMargin]
  simp [lift,complexify_apply,Rotation.axis,Fin.sum_univ_three]
  linarith [h₁ 0,h₁ 1,h₁ 2,abs_nonneg (z 0).im]

variable {Q : FieldLaw 2} (B : Reflection Q)

/-- The bound holds with a constant independent of the reading vector. -/
theorem probe_quadratic (p : Probe) {R : ℝ} (hR : 0 < R) (hp : ∀ i, 9*R < p.position i 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ χ : B.Space, ∃ A : Point 2 → Point 2 →L[ℝ] ℝ,
      ∀ u h : Point 2, ‖u‖ < R → ‖h‖ < R → ∀
        (h₁ : ∀ i, 0 < p.position i 0 + u 0) (h₂ : ∀ i, 0 < p.position i 0 + (u+h) 0),
        |(⟪χ,B.vector (moved p (u+h) h₂)⟫_ℂ).re - (⟪χ,B.vector (moved p u h₁)⟫_ℂ).re - A u h| ≤
          C * ‖χ‖ * ‖h‖^2 := by
  let H := B.mirrors.axis 0
  let e : Point 2 := (8*R) • Rotation.axis 0
  have he : e 0 = 8*R := by simp [e,Rotation.axis]
  let p₀ : Probe := ⟨p.n,p.label,fun k => p.position k - e,fun i => by
    change 0 < p.position i 0 - e 0
    rw [he]
    linarith [hp i],fun _ _ h => p.positive.2 (sub_left_injective h)⟩
  refine ⟨4*‖B.vector p₀‖/R^2,by positivity,fun χ => ?_⟩
  let φ (z : Fin 3 → ℂ) : ℂ := ⟪χ,physical H (lift R z) (B.vector p₀)⟫_ℂ
  have hφ : DifferentiableOn ℂ φ (ball 0 (2*R)) := by
    have hd : DifferentiableOn ℂ (fun z => physical H (lift R z)) (ball 0 (2*R)) :=
      (physical_diff H).comp ((differentiable_const _).add differentiable_id).differentiableOn
        fun z hz => lift_margin (mem_ball_zero_iff.mp hz)
    exact ((innerSL ℂ χ).differentiable.comp_differentiableOn
      (hd.clm_apply (differentiableOn_const _)))
  have hK : ∀ z ∈ ball (0 : Fin 3 → ℂ) (2*R), ‖φ z‖ ≤ ‖χ‖ * ‖B.vector p₀‖ := fun z _ =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((physical H (lift R z)).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (physical_bound H B.mirrors _))) (norm_nonneg _))
  have hv (d : Point 2) (hd : ‖d‖ < 2*R) (h₁ : ∀ i, 0 < p.position i 0 + d 0) :
      φ (complexify d) = ⟪χ,B.vector (moved p d h₁)⟫_ℂ := by
    have hd₀ : |d 0| < 2*R := (norm_le_pi_norm d 0).trans_lt hd
    have hn : 0 ≤ (e+d) 0 := by
      rw [Pi.add_apply,he]
      linarith [(abs_lt.mp hd₀).1]
    have hm := Plate.physical_move B p₀ (e+d) hn
    have hl : lift R (complexify d) = fun j => (((e+d) j : ℝ) : ℂ) := by
      rw [lift,← map_add]
      rfl
    have hq : Plate.move p₀ (e+d) hn = moved p d h₁ := by
      simp only [Plate.move,moved,p₀]
      congr 1
      funext k
      abel
    change ⟪χ,physical H (lift R (complexify d)) (B.vector p₀)⟫_ℂ = _
    rw [hl,hm,hq]
  refine ⟨fun u => Complex.reCLM.comp (((fderiv ℂ φ (complexify u)).restrictScalars ℝ).comp
    complexify),fun u h hu hh h₁ h₂ => ?_⟩
  have hq := quadratic hR hφ hK (u := complexify u) (h := complexify h)
    (by rwa [complexify_norm]) (by rwa [complexify_norm])
  rw [← map_add,hv (u+h) ((norm_add_le _ _).trans_lt (by linarith)) h₂,
    hv u (by linarith) h₁,complexify_norm] at hq
  refine le_trans ?_ (hq.trans_eq (by ring))
  have hr : ((⟪χ,B.vector (moved p (u+h) h₂)⟫_ℂ).re - (⟪χ,B.vector (moved p u h₁)⟫_ℂ).re -
      (fderiv ℂ φ (complexify u) (complexify h)).re) =
      (⟪χ,B.vector (moved p (u+h) h₂)⟫_ℂ - ⟪χ,B.vector (moved p u h₁)⟫_ℂ -
        fderiv ℂ φ (complexify u) (complexify h)).re := by
    rw [Complex.sub_re,Complex.sub_re]
  exact (congrArg abs hr).trans_le (Complex.abs_re_le_norm _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
