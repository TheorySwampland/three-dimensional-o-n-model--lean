module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use a physical comparison with a local insert to obtain the improved degree-zero price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Stress.Fixed Stress.Fixed.Construction
open Critical Filter Finset MeasureTheory NonGaussian WordJet PowerSeries TreeJet
open Recovery.Letter (Sensor)
open scoped Classical Topology

attribute [local instance] Panel.finite

variable {A κ : Type} [Fintype A] [Fintype κ]
    {L : ℕ} {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {Y : Panel (↥V → A)} {P : Sensor A 0 L}
    {R T : Menu (↥V → A)} {m n : ℕ} {z : Site}
    {K H M δ ε : ℝ} {O : (↥V → A) → Direction}

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem price (hν : IsFreeBoundaryState betaChi d.ν) (hm : Measured P d.ν S.law)
    (hf : ∀ x, coeff 0 (R.value x) = R.observed x)
    (hg : ∀ x, coeff 0 (T.value x) = T.observed x)
    (hr : ∀ a, (R.p a).Uses Y.regionᶜ) (ht : ∀ a, (T.p a).Uses Y.regionᶜ)
    (hy : Y.kernel.Uses Y.region) (hz : Y.kernel.Housed P z n) (hn : n ≤ m)
    (hu : Y.charge = Y.kernel.reference P z n m)
    (ha : Y.charge.Domination d.u.M₀) (hδ : 0 ≤ δ)
    (hv : Guard d.k d.r Y.regionᶜ (R.value-T.value) H)
    (hi : ∀ X : Observable, IsBoundedObservable X → DependsOn X (box m : Set Site) →
      |∫ σ, (R.reading P z-T.reading P z) σ * X σ ∂d.ν.toMeasure| ≤ δ*prediction X m) :
    Rated S d Y (R.value-T.value) 0 (δ*d.u.M₀) H := by
  refine Rated.zero (mul_nonneg hδ (zero_le_one.trans d.u.forward.1)) hv ?_
  intro g
  rw [real hν hm hf hg hr ht hy z g,mul_assoc]
  have hb : prediction (Y.kernel.shifted P z g) m ≤ d.u.M₀*Y.charge.absMean g := by
    have hn' := (ha g).2
    rw [hu] at hn' ⊢
    exact hn'
  exact (hi _ (Y.kernel.shifted_bounded P z g)
    ((hz g).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hn)))).trans
      (mul_le_mul_of_nonneg_left hb hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
