module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Test
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-! A Taylor coefficient of a locally supported normal kernel is itself supported and normal. Quotienting by the closed subspace avoids differentiating any moving point masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

theorem coefficient_mem {f : ℝ → V} {p : FormalMultilinearSeries ℝ ℝ V} {t : ℝ}
    (h : HasFPowerSeriesAt f p t) (L : Submodule ℝ V) (hc : IsClosed (L : Set V))
    (hf : ∀ᶠ y in 𝓝 t, f y ∈ L) (k : ℕ) :
    p.coeff k ∈ L := by
  let _ : IsClosed (L : Set V) := hc
  obtain ⟨_,hp⟩ := h
  have hz : L.mkQL ∘ f =ᶠ[𝓝 t] 0 := by
    filter_upwards [hf] with y hy
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr hy
  have he := (L.mkQL.comp_hasFPowerSeriesOnBall hp).hasFPowerSeriesAt.eq_zero_of_eventually hz
  have hk := congrArg (fun q : FormalMultilinearSeries ℝ ℝ (V ⧸ L) => q.coeff k) he
  exact (Submodule.Quotient.mk_eq_zero _).mp hk

theorem coefficient {f : ℝ → Map P Q} {p : FormalMultilinearSeries ℝ ℝ (Map P Q)}
    {t : ℝ} {S : P → Q → Prop} (h : HasFPowerSeriesAt f p t)
    (hn : ∀ᶠ y in 𝓝 t, Normal (f y)) (hs : ∀ᶠ y in 𝓝 t, Supported S (f y)) (k : ℕ) :
    Normal (p.coeff k) ∧ Supported S (p.coeff k) :=
  coefficient_mem h (allowed S) (closed S) (hn.and hs) k

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
