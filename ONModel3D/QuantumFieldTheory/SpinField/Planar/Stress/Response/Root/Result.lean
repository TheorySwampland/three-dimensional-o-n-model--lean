module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Enlarge

/-! The same oriented Gaussian net supplies the two-window detector
at fixed spacing and the physical tensor along the report schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)
open Displacement


variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {k : ℕ} {V : Grid.Window} {H : Grid.Marks}
    {α κ A C γ c D q a₀ a₁ C₀ C₁ : ℝ}

theorem CoarseTail.bound (hw : CoarseTail ν z V H k A) (hk : 4 ≤ (k:ℝ))
    (hA : 1 < A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hd : Shell.Detects ν)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Coarse.Bound ν z μ (Grid.Net.reading V ν H k) A :=
  (hw.expansion hν hS hk (zero_le_one.trans hA.le)).bound
    (Coarse.net_moment hν V H hk (zero_le_one.trans hA.le))
    hA hν ht hd ho he ha₀ ha₁ h₀ h₁ hS h

theorem Tail.cellResponse (hw : Tail ν z V H k A (reportScale α κ))
    (hb : RootBound ν (Grid.Net.reading V ν H k) (reportScale α κ) A C γ c D q)
    (hk : 4 ≤ (k:ℝ)) (hs : Parameters α κ) (hA : 1 < A) (hC : 102 ≤ C)
    (hγ : 1 < A * γ) (hc : 0 < c) (hD : 0 < D) (hq : 0 ≤ q)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (hd : Shell.Detects ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    CellResponse ν z (Mesh.physical (Grid.Net.reading V ν H k) (reportScale α κ) A) := by
  have hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1 := by
    linarith only [hs.alpha_le, mul_le_mul_of_nonneg_left hs.kappa_lt.le hs.alpha.le]
  have hh := reportScale_bound hs.alpha hs.kappa
  have ha := zero_le_one.trans hA.le
  have hl := (Grid.Net.localBound V H hν hk hs.alpha hs.kappa hδ ha).mono_radius hh hC
  have hw' := hw.expansion hν hS hk ha
    (tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto_zero, hh.positive⟩) hs.length
  exact hb.cellResponse hl hw' hs hA (by linarith) hγ hc hD hq
    (Grid.Net.bound_pos V hk) (by norm_num) ho he ha₀ ha₁ h₀ h₁ hν ht hd hS h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
