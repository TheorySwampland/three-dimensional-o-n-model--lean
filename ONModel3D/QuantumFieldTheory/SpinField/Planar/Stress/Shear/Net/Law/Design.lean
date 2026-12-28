module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Measurable

/-! Design assumptions shared by all three parts of the Taylor
expansion. Only the deterministic geometric coefficients vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

variable {I A : Type} [MeasurableSpace A] {D : A → Table I}
    {μ : FieldLaw 2} {x : Point 2} {r c B M : ℝ}

structure Design (μ : FieldLaw 2) (D : A → Table I) (x : Point 2) (r c B M : ℝ) : Prop where
  measurable : MeasurablePlan M D
  valid : ∀ a, (D a).Valid μ c B
  supported : ∀ a, (D a).Supported x r
  scale : 1 ≤ M
  origin : ∀ a, (D a).pos (D a).root = 0
  colored : ∀ a, (D a).Colored

def affine (D : A → Table I) (H : Tensor) : A → Weight I :=
  fun a => Response.Root.affine H (D a).layout

def correction (D : A → Table I) (v : Point 2 → Point 2) (h : ℝ) (x : Point 2) :
    A → Weight I :=
  fun a => Response.Root.correction v (D a).layout h x 0

theorem MeasurablePlan.layout (h : MeasurablePlan M D) :
    Grid.MeasurablePlan M (fun a => (D a).layout) where
  pos := h.pos
  cutoff := h.cutoff
  signal _ := measurable_const
  velocity _ _ _ := measurable_const

theorem Design.affine_bound (h : Design μ D x r c B M)
    {H : Tensor} {C : ℝ} (hc : 0 ≤ C) (he : ∀ i j, |H i j| ≤ C) :
    ValidPlan μ D x r c B M (180*C) (affine D H) where
  measurable := h.measurable
  weights := Response.Root.measurable_affine h.measurable.layout H
  valid := h.valid
  supported := h.supported
  scale := zero_le_one.trans h.scale
  limit := by positivity
  bounded a := Response.Root.bounded_affine (h.origin a) h.scale hc he

theorem Design.affine_plan (h : Design μ D x r c B M) (H : Tensor) :
    ∃ L, ValidPlan μ D x r c B M L (affine D H) := by
  let C := ∑ i, ∑ j, |H i j|
  refine ⟨180*C, h.affine_bound (by unfold C; positivity) (fun i j => ?_)⟩
  refine (Finset.single_le_sum (f := fun v => |H i v|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun u => ∑ v, |H u v|) (fun _ _ => by positivity)
    (Finset.mem_univ i)

open scoped ContDiff in
theorem Design.correction_plan (d : Design μ D x r c B M) {h C : ℝ} {v : Point 2 → Point 2}
    (hh : 0 < h) (hc : 0 ≤ C) (hv : ContDiff ℝ ∞ v) {k : ℕ}
    (hb : Chain.LocalBound (Response.Flux.rigid v) (Response.Flux.triangle v) x (2*(h*M)) C k) :
    ValidPlan μ D x r c B M (50000 * C * 2 ^ (k+3) * (h*M)^k) (correction D v h x) where
  measurable := d.measurable
  weights := Response.Root.measurable_correction d.measurable.layout
    (e := fun _ => 0) measurable_const hv h x
  valid := d.valid
  supported := d.supported
  scale := zero_le_one.trans d.scale
  limit := by have := d.scale; positivity
  bounded a := Response.Root.correction_bound (d.origin a) hh d.scale
    (by rw [norm_zero]; exact hh.le) hc hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
