module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Fields

/-! Evaluate both the magnetic dilation and the normalized center on the physical positive-width chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d)

local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u

open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Packet.Field.Low (Setup)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m r M n l j k : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (W₀ : Fields a (Δ+2*σ)) (hg : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) (sp : Spectrum Q Δ)
    {b : Mark.Book κ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {y : (Fin r → ℝ) → Table.Map X.F.Tone}

local notation "J" => Letter.Period.Separated.Quotient a.drift M
local notation "φ" => Mark.Trace.jet a.drift M
local notation "o" => (X.plain hd)
local notation "x" => (X.origin hd ∘ y)

open Letter.Period.Magnetic.Germ (sample specialize formal)
open Letter.Period.Separated (residue along)
open UniqueCFT.Rigidity.Arc (realForm)
open Selection.Return.Local
local notation "π₀" => Letter.Period.Separated.project a.drift M

include hd hg ht sp in
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem charge_jet
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = X.base)
    (hp : b.Printed (W₀.jet M) (Fields.dual a M D) X.F
      (fun w => (X.m.a⁻¹)^count w.2 • (φ).diagram X.o η y w)) :
    specialize ψ (formal (factor X.o η ∘ y)) = ((realForm n).val.comp ψ)
        (W₀.charge M X.F.ratio.val) ∧
    specialize ψ (formal (Mark.centerWeight X.o η y)) = ((realForm n).val.comp ψ)
        (W₀.charge M X.F.ends.unit.val⁻¹) := by
  have hx := (X.origin_analytic hd (y 0)).comp hy
  have hx₀ : x 0 = X.F.slice o η.width := by rw [Function.comp_apply,hy₀,X.origin_base]
  have pr : b.Printed (W₀.jet M) (Fields.dual a M D) X.F ((φ).diagram o η x) := by
    rw [funext (X.origin_diagram hd (φ) hy)]
    exact hp
  have hw := X.window sp hd hg ht
  have hf := W₀.jet_factor M X.h.fit X.valid.paid X.c.lattice hw.gauge hx hx₀ pr
  have hv := hy.continuousAt.tendsto
  rw [hy₀] at hv
  have he : factor o η ∘ x =ᶠ[𝓝 0] factor X.o η ∘ y := by
    filter_upwards [hv.eventually (X.old_factor hd),hv.eventually (X.ordinary_factor hd)]
      with z h₁ h₂
    exact h₁.symm.trans h₂
  have hq : sample a.drift M (factor X.o η ∘ y) = π₀ (W₀.charge M X.F.ratio.val) := by
    rw [sample,← Letter.Period.Magnetic.Germ.congr he]
    exact hf
  have hr : residue a.experiment.zero (π₀ (W₀.charge M X.F.period)) = X.F.period^Δ := by
    rw [Letter.Period.Separated.residue_project,Fields.charge,Pair.residue_eval,
      Short.Power.character_at _ _ (Smooth.base_one v) W₀.prepared.base]
  have hc := W₀.character («J» := J) M π₀
  have ht' := Print.center_unit (M := M) (D := a.drift) («χ» := π₀ ∘ W₀.charge M)
    a.experiment.zero X.gauge hy hy₀ X.c.lattice hc hr hq
  exact ⟨congrArg (along hn ψ) hq,congrArg (along hn ψ) ht'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
