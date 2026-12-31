module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Density.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Similarities preserve joint distributions. In particular the
mollified mean of a spherical radial source is exactly radial about
the same point, at every fixed sampling radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

open Critical Filter MeasureTheory Real Set Matrix
open QFTInfra.Foundation (Point radius)
open Sphere.Probe (trim trim_compact trim_eventual punctured joint valued_joint joint_limit)
open Stress (Tensor)
open Stress.Geometry (radius_sq reflection_apply reflection_orthogonal radius_mulVec radius_smul)
open Stress.Geometry.Probe (component_compact)
open Stress.Fixed.Construction.Response.Smoothing (density_radial)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A B ε s : ℝ} {F G : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {f g a b : RealTest}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem similarity (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    {M : Tensor} (hM : M.transpose * M = 1) (hs : 0 < s) (z : Point 2)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (h₁ : ∀ x, a (s • (M *ᵥ x) + z) = s^(Δ-3) * f x)
    (h₂ : ∀ x, b (s • (M *ᵥ x) + z) = s^(Δ-3) * g x) :
    Sphere.Probe.joint (reading hu f) (reading hu g) = Sphere.Probe.joint (reading hu a) (reading hu b) := by
  let F₀ := fun i => componentTest (N := 2) 0 (![f,g] i)
  let G₀ := fun i => componentTest (N := 2) 0 (![a,b] i)
  have hf₀ : ∀ i, HasCompactSupport ⇑(F₀ i) := by
    intro i
    fin_cases i
    · exact component_compact 0 hf
    · exact component_compact 0 hg
  obtain ⟨H,hH,h₃⟩ := (hc 2 F₀ hf₀).1 M z s hM hs
  have hm' : M * M.transpose = 1 := mul_eq_one_comm.mp hM
  have hG : H = G₀ := by
    funext i
    apply SchwartzMap.ext
    intro y
    let x := M.transpose *ᵥ (s⁻¹ • (y-z))
    have he : s • (M *ᵥ x) + z = y := by
      unfold x
      rw [mulVec_mulVec,hm',one_mulVec,smul_inv_smul₀ hs.ne',sub_add_cancel]
    rw [← he,h₃]
    change s ^ (Δ-3) • (![f,g] i x • EuclideanSpace.single (0 : Fin 2) (1:ℝ)) =
      ![a,b] i (s • (M *ᵥ x) + z) • EuclideanSpace.single (0 : Fin 2) (1:ℝ)
    rw [← mul_smul]
    exact congrArg (· • EuclideanSpace.single (0 : Fin 2) (1:ℝ)) (by
      fin_cases i
      · exact (h₁ x).symm
      · exact (h₂ x).symm)
  rw [hG] at hH
  have hm (L : Fin 2 → SpinTest 2) : Measurable (fun x : Field 2 => fun i => x (L i)) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have hv : Measurable (fun z : Fin 2 → ℝ => (z 0,z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h := congrArg (Measure.map (fun z : Fin 2 → ℝ => (z 0,z 1))) hH
  erw [Measure.map_map hv (hm _),Measure.map_map hv (hm _)] at h
  exact (valued_joint hu f g).trans (h.trans (valued_joint hu a b).symm)

theorem reflection {x y : Point 2} (h : radius x = radius y) :
    ∃ M : Tensor, M.transpose*M = 1 ∧ M *ᵥ x = y := by
  by_cases he : x = y
  · exact ⟨1,by simp,by rw [one_mulVec,he]⟩
  have hh := sub_ne_zero.mpr he
  refine ⟨Stress.reflection (x-y),reflection_orthogonal hh,?_⟩
  have h₁ : radius (x-y)^2 = 2 * ((x-y) ⬝ᵥ x) := by
    have h₂ := congrArg (fun t : ℝ => t^2) h
    rw [radius_sq,radius_sq] at h₂
    rw [radius_sq,dotProduct_sub,sub_dotProduct,sub_dotProduct,dotProduct_comm x y,h₂]
    ring
  have h₂ := sq_pos_of_pos (Stress.Geometry.radius_pos hh)
  have h₃ : (2 / radius (x-y)^2) * ((x-y) ⬝ᵥ x) = 1 := by
    rw [div_mul_eq_mul_div,div_eq_iff h₂.ne',one_mul]
    exact h₁.symm
  rw [reflection_apply,h₃,one_smul,sub_sub_cancel]

theorem profile_radial (hc : Stress.ConformalLaw (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hF : ContDiff ℝ ∞ F)
    (h : Upper (3-Δ) A F) (hx : Bulk hu F X)
    (hr : ∀ x y, radius x = radius y → F x = F y)
    {φ : Mean.Functional} (hφ : Mean.Law hu X φ) (hε : 0 < ε)
    {x y : Point 2} (he : radius x = radius y) :
    Mean.profile φ ε x = Mean.profile φ ε y := by
  obtain ⟨M,hM,hm⟩ := reflection he
  rw [Mean.profile_read hφ hε,Mean.profile_read hφ hε]
  have ht := hx.limit hΔ (puncture hF h)
  refine joint_mean (joint_limit ht (tendsto_const_nhds (x := reading hu (Mean.sample hε x)))
    ht (tendsto_const_nhds (x := reading hu (Mean.sample hε y))) (fun n => ?_))
  refine similarity hu hc hM one_pos 0 (trim_compact F 0 n)
    (Mean.sample_window hε x).1 (fun z => ?_) (fun z => ?_)
  · rw [one_smul,add_zero,one_rpow,one_mul]
    change trim F 0 n (M *ᵥ z) = trim F 0 n z
    rw [trim,trim,sub_zero,sub_zero,hr _ _ (radius_mulVec hM z)]
    simp only [Stress.Geometry.interaction_radius,radius_mulVec hM]
  rw [one_smul,add_zero,one_rpow,one_mul,Mean.sample_apply,Mean.sample_apply,← hm,← mulVec_sub,
    Mean.kernel,Mean.kernel]
  refine congrArg (_ * ·) (density_radial ?_)
  rw [radius_smul (inv_nonneg.mpr hε.le),radius_smul (inv_nonneg.mpr hε.le),radius_mulVec hM]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density
