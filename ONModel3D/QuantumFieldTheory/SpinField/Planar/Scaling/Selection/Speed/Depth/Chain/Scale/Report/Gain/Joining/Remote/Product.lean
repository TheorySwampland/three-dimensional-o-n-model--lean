module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Remote.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Estimate

/-! True bounded test pairings control the damped norm at both ends.
The intermediate part of the annulus then uses the centered contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Filter MeasureTheory Recovery.Smooth.Exterior Network.Flow
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

namespace Decorrelation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {v : E} {P : Submodule ℝ E} {f : ι → E}
    {B C q θ θe L : ℝ} {μ : FieldLaw 2}

/-- A bounded test paired with the image of a positive reading is
measured on the same probability space as the original reading. -/
structure Reading (μ : FieldLaw 2) (T : E →L[ℝ] E) (v : E) (f : ι → E) (L : ℝ)
    (X : Field 2 → ℝ) (u : E) : Prop where
  vacuum : ⟪u,v⟫ = ∫ ω, X ω ∂μ.toMeasure
  unit : ‖u‖ ≤ 1
  pair : ∀ m : ℕ, ∀ i, ∃ Z : Field 2 → ℝ, (∀ ω, |Z ω| ≤ L) ∧
    ⟪f i,(T^m) u⟫ = ∫ ω, Z ω * X ω ∂μ.toMeasure

theorem Reading.applied (h : Cut.Estimate T v P f q θ θe L C)
    {X : Field 2 → ℝ} {u : E} (hr : Reading μ T v f L X u)
    {D : Set (Point 2)} (hm : Measurable[information D] X)
    (hx : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    End T v u C q (∫ ω, X ω ∂μ.toMeasure) := by
  have hi : Integrable X μ.toMeasure :=
    (integrable_const (1:ℝ)).mono' (hm.mono (information_le _) le_rfl).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hx ω).1]; exact (hx ω).2)

  have ha : 0 ≤ ∫ ω, X ω ∂μ.toMeasure := integral_nonneg fun ω => (hx ω).1
  refine ⟨hr.vacuum,ha,hr.unit,h.high u _ ha ?_⟩
  intro m i
  obtain ⟨Z,hZ,hg⟩ := hr.pair m i
  rw [hg,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (hi.const_mul L)
      (.of_forall fun ω => ?_))
  change |Z ω * X ω| ≤ L * X ω
  rw [abs_mul,abs_of_nonneg (hx ω).1]
  exact mul_le_mul_of_nonneg_right (hZ ω) (hx ω).1

/-- Both readings are taken in one radial space, after changing scale
and inverting the outer one. The pairing uses the original joint mean. -/
def Paired (μ : FieldLaw 2) (B : ℝ) (T : E →L[ℝ] E) (v : E) (f : ι → E) (L : ℝ) : Prop :=
  ∀ {r t : ℕ} {X Y : Field 2 → ℝ}, B^2 * (1+(r:ℝ)) ≤ t →
    Measurable[information (core (1+(r:ℝ)))] X →
    Measurable[information (outside t)] Y →
    (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
    ∃ n : ℕ, (t:ℝ) ≤ B^(n+3) * (1+(r:ℝ)) ∧
      ∃ u w : E, Reading μ T v f L X u ∧ Reading μ T v f L Y w ∧
        ⟪(T^n) u,w⟫ = ∫ ω, X ω * Y ω ∂μ.toMeasure

theorem Paired.exposed (h : Cut.Estimate T v P f q θ θe L C) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hθ : 0 ≤ θ) (hs : Cut.Symmetric T) (hv : T v = v) (hn : ‖v‖ = 1)
    (hp : Paired μ B T v f L) : Exposed μ B ((C+1)^2) q θ := by
  have ha : Axis T v θ := ⟨hv,hn,hs,fun x hx =>
    h.gap x ((real_inner_comm x v).trans hx)⟩
  intro r t X Y ht hx hy hu hw
  obtain ⟨n,h₀,u,w,h₁,h₂,h₃⟩ := hp ht hx hy hu hw
  exact ⟨n,h₀,pair_estimate ha hθ hC hq (h₁.applied h hx hu) (h₂.applied h hy hw) h₃⟩

end Decorrelation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
