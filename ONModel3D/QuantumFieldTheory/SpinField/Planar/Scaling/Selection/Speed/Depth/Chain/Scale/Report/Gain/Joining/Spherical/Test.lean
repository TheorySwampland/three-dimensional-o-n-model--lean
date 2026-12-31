module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Window

/-! A bounded magnetic test admits both interior and exterior readings at every scale. The same bound applies in every placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter Network.Flow Decorrelation
open Stress.Insertion.Radial (flow_symm)

/-- Placement and inversion of the entire Borel observable preserve its
pointwise bound. The actual representative may vary with the sphere. -/
def Test (s : Data Q K Δ) (X : Field 2 → ℝ) (v : Hall K Δ) : Prop :=
  ∀ L : ℝ, (∀ ω, |X ω| ≤ L) → ∀ r : Spacing,
    (∃ (P : Inner Q 0 r) (Z : Field 2 → ℝ), inward s 0 r P = v ∧
      (P : Ambient Q) =ᵐ[Q.toMeasure] Z ∧ ∀ ω, |Z ω| ≤ L) ∧
    (∃ (F : Outer s 0 r) (Z : Field 2 → ℝ), outward s 0 r F = v ∧
      (F : Ambient Q) =ᵐ[Q.toMeasure] Z ∧ ∀ ω, |Z ω| ≤ L)

variable {ι : Type*} {f : ι → Hall K Δ} {B L : ℝ} {X Y : Field 2 → ℝ}

theorem inner_ae {u v : Ambient Q} (hu : u =ᵐ[Q.toMeasure] X)
    (hv : v =ᵐ[Q.toMeasure] Y) :
    ⟪u,v⟫ = ∫ ω, X ω * Y ω ∂Q.toMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,hv] with ω hx hy
  rw [Real.inner_apply,hx,hy]

theorem norm_unit {u : Ambient Q} (hu : u =ᵐ[Q.toMeasure] X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) : ‖u‖ ≤ 1 := by
  rw [← Law.norm_constant Q]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hu,Law.constant_ae Q] with ω he h₁
  rw [he,h₁,Real.norm_of_nonneg (hx ω).1,norm_one]
  exact (hx ω).2

variable (s : Data Q K Δ) {r : Spacing}

theorem read_inside (hB : 1 < B) (hf : ∀ i, Cut.Bounded (Test s) L (f i))
    (P : Inner Q 0 r) (he : (P : Ambient Q) =ᵐ[Q.toMeasure] X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    Reading Q (radial K Δ B) (vacuum K Δ) f L X (inward s 0 r P) := by
  refine ⟨(inner_mean s r P).trans (integral_congr_ae he),
    (inward_norm s 0 r P).trans (norm_unit he hx),?_⟩
  intro m i
  obtain ⟨A,hA,ha⟩ := hf i
  have hb := pow_pos (zero_lt_one.trans hB) m
  let R : Spacing := ⟨r.val * B^m,mul_pos r.property hb⟩
  have hr : r.val = R.val * (B⁻¹ ^ m) := by
    rw [inv_pow]
    exact (mul_inv_cancel_right₀ hb.ne' _).symm
  obtain ⟨F,Z,hF,hZ,hz⟩ := (hA L ha R).2
  refine ⟨Z,hz,?_⟩
  rw [← hF,real_inner_comm,cross_power s hB hr P F,real_inner_comm]
  exact inner_ae hZ he

theorem read_outside (hB : 1 < B) (hf : ∀ i, Cut.Bounded (Test s) L (f i))
    (F : Outer s 0 r) (he : (F : Ambient Q) =ᵐ[Q.toMeasure] X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    Reading Q (radial K Δ B) (vacuum K Δ) f L X (outward s 0 r F) := by
  refine ⟨(outer_mean s r F).trans (integral_congr_ae he),
    (outward_norm s 0 r F).trans (norm_unit he hx),?_⟩
  intro m i
  obtain ⟨A,hA,ha⟩ := hf i
  have ht := Multiple.Expansion.unit_pow (unit_inv hB) m
  let p : Spacing := ⟨r.val * (B⁻¹ ^ m),mul_pos r.property ht.1⟩
  obtain ⟨P,Z,hP,hZ,hz⟩ := (hA L ha p).1
  refine ⟨Z,hz,?_⟩
  rw [← hP,step_pow s hB,← flow_symm s.conformal s.bounded ht,← step_pow s hB,
    cross_power s hB (n := m) (r := p) (R := r) rfl P F]
  exact inner_ae hZ he

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
