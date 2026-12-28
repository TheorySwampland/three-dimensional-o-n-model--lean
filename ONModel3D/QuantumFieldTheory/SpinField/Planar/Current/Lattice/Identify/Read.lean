module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Pair.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Window

/-!
# A local magnetic function against an antisymmetric pair of windows

The windows lie outside a ball which contains the tests of the local
function. The contraction to the radial space turns the ordinary L²
norm of the function into a bound by the norm of the antisymmetric pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter Stress
open Critical.Interaction hiding radius
open Scaling QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress.Geometry
open Stress.Insertion.Radial (state state_smooth)
open Stress.Shear.Net (Space Inside localSpace)
open Stress.Shear.Net.Pair
open Stress.Shear.Net.Window (unitTest unit_support unit_compact unit_apply contraction
  contraction_norm exterior_read raw)
open Stress.Shear.Positive (Magnetic Points outside places)
open Stress.Multiple.Expansion.Window (Block)
open Current.SpinOne (labels sign)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {f g : RealTest}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

def ordered (f g : RealTest) (l : Fin 2 → Fin 2) : Block := ⟨2, l, ![f, g]⟩

private theorem mass_label (Δ : ℝ) (l : Fin 2 → Fin 2) (f g : RealTest) (x : Point 2)
    (r : Spacing) (y : Config 2 2) :
    Shear.Net.Window.mass ((ordered f g l).map (unitTest Δ r x)).f (unscale x r y) =
      ((r.val ^ (Δ - 3))⁻¹) ^ 2 * mass f g y :=
  mass_unscale Δ 0 f g x r y

private theorem exterior_label (h : Far x r f g) (Δ : ℝ) (l : Fin 2 → Fin 2) :
    Shear.Net.Window.Exterior ((ordered f g l).map (unitTest Δ r x)) :=
  ⟨(h.exterior Δ 0).compact, (h.exterior Δ 0).outer, (h.exterior Δ 0).separate⟩

private theorem outside_label (K : Kernel 2) (Δ : ℝ) (l : Fin 2 → Fin 2) (x : Point 2)
    (r : Spacing) (y : Config 2 2) :
    outside K Δ l (unscale x r y) = (r.val ^ (2 * Δ) * Shear.Net.Pair.weight Δ (relative x y)) •
      (r.val ^ (2 * Δ) • state (magneticExtension K) Δ l
        (places (relative x y).1 (relative x y).2 r.val)) := by
  have hw : (∏ j, radius (inversion (unscale x r y j)) ^ (2 * Δ)) =
      r.val ^ (2 * Δ) * Shear.Net.Pair.weight Δ (relative x y) * r.val ^ (2 * Δ) := by
    change (∏ j, radius ((inversion ∘ unscale x r y) j) ^ (2 * Δ)) = _
    rw [inverse_unscale]
    simp only [places, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Shear.Net.Pair.weight,
      radius_smul r.property.le,
      Real.mul_rpow r.property.le (show 0 ≤ radius _ from Real.sqrt_nonneg _)]
    ring
  rw [outside, hw, inverse_unscale, smul_smul]

/-- The response of a radial vector at two exterior points. -/
def answer (K : Kernel 2) (Δ : ℝ) (V : Magnetic K Δ) (x : Point 2) (r : ℝ)
    (f g : RealTest) (l : Fin 2 → Fin 2) (y : Config 2 2) : ℝ :=
  mass f g y * (Shear.Net.Pair.weight Δ (relative x y) * (r ^ (2 * Δ) *
    ⟪V, state (magneticExtension K) Δ l (places (relative x y).1 (relative x y).2 r)⟫))

theorem answer_integrable (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (h : Far x r f g) (V : Magnetic K Δ) (l : Fin 2 → Fin 2) :
    Integrable (answer K Δ V x r.val f g l) := by
  let F := fun y => Shear.Net.Pair.weight Δ (relative x y) * (r.val ^ (2 * Δ) *
    ⟪V, state (magneticExtension K) Δ l (places (relative x y).1 (relative x y).2 r.val)⟫)
  have hh : HasCompactSupport (fun y => mass f g y * F y) :=
    (mass_compact h.left h.right).mul_right
  apply Continuous.integrable_of_hasCompactSupport _ hh
  apply continuous_of_tsupport
  intro y hy
  have hy' := mass_support f g (tsupport_mul_subset_left (f := mass f g) (g := F) hy)
  have hp := h.fits hy'
  obtain ⟨h₁, h₂⟩ := h.ne hy'
  have hw := relative_continuous h₁ h₂
  have hq : Continuous (fun v : Points => places v.1 v.2 r.val) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [places] <;> fun_prop
  have hs := (state_smooth hc l (hp.good r.property le_rfl)).continuousAt
  have hk := (hs.comp (f := fun v : Points => places v.1 v.2 r.val) hq.continuousAt).comp
    (f := relative x) hw
  exact (mass_continuous f g).continuousAt.mul (((weight_continuous Δ hp.proper).comp hw).mul
    (continuousAt_const.mul ((continuousAt_const (y := V)).inner hk)))

theorem label_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ)
    (Q : localSpace μ x r.val) (hf : Far x r f g) (l : Fin 2 → Fin 2) :
    ⟪(Q : Space μ), Shear.Net.Law.product hm ![componentTest (l 0) f, componentTest (l 1) g]⟫ =
      ∫ y, answer K Δ (contraction hν hS h hm x r Q) x r.val f g l y := by
  have he := exterior_read hν hS h hm x r Q (exterior_label hf Δ l)
  have hr : raw hm (ordered f g l) =
      Shear.Net.Law.product hm ![componentTest (l 0) f, componentTest (l 1) g] := by
    unfold raw
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [Shear.Net.Window.unplace, hr] at he
  let V := contraction hν hS h hm x r Q
  let F := fun w : Config 2 2 =>
    Shear.Net.Window.mass ((ordered f g l).map (unitTest Δ r x)).f w * ⟪V, outside K Δ l w⟫
  refine he.trans ((integral_unscale x r F).trans ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (r.val ^ 6)⁻¹ * (Shear.Net.Window.mass ((ordered f g l).map (unitTest Δ r x)).f
    (unscale x r y) * ⟪V, outside K Δ l (unscale x r y)⟫) = answer K Δ V x r.val f g l y
  rw [mass_label, outside_label, real_inner_smul_right, real_inner_smul_right, answer]
  linear_combination (mass f g y * (Shear.Net.Pair.weight Δ (relative x y) * (r.val ^ (2 * Δ) *
    ⟪V, state (magneticExtension K) Δ l (places (relative x y).1 (relative x y).2 r.val)⟫))) *
      scale_cancel Δ r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
