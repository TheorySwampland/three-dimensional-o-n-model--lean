module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Menu.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Trace.Screen

/-! The same printed stamp widens to the graph price. Its magnetic
normalization supplies the remote substitutions in the menu relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Filter Finset Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Calibration.High.Interpret (Stamp)
open Acceleration.Menu (Signal Column)
open Acceleration.Support (Space toSlot)
open Slot (scale pairing)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Report (Grading colors vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] {Q : FieldLaw 2} {Δ p d u σ C T : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} {X : Supply κ Q Δ p d u η}
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val} {ℓ m j i b k k₀ : ℕ}
    (z : Column X s h hw (scale X.F ℓ).val m j i b k C T)
    (D : Grading X.F m) (hv : (scale X.F ℓ).val/2 < 1/2)

local notation "r" => Subtype.val (scale X.F ℓ)
local notation "Q₀" => word ℓ D h.upper h.fit.one θ (s.input b)
local notation "w₀" => X.F.widen η.val θ.val
local notation "V" => X.atWidth θ h.width

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

theorem sampled_column (sp : Flow.Spectrum Q Δ) (hg : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (ht : Δ+2*σ ≤ 3) (hR : s.R = (V).replacement hg sp k₀)
    (hY : ∑ a, s.input b a = vacuum X.F u θ)
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hc : ∀ a, clearance X.F r m j i (X.F.ends.inner a))
    (he : r/(width m:ℝ)*X.F.ratio.val^k = (scale X.F i).val) (hk : k ≠ 0)
    {y : ℝ → Table.Map X.F.Tone} (h₀ : y 0 = X.base) (hy : AnalyticAt ℝ y 0)
    (hM : ∀ᶠ t in 𝓝 (0:ℝ), ∃ S : Stamp X.h X.m.a X.o (y t), X.Magnetic σ k₀ (y t) S)
    (x : low Q Δ p) :
    ∃ f : ℝ → Space X.F (r/2) r {0}, AnalyticAt ℝ f 0 ∧
      f 0 = z.source x - ∑ w, z.Y.probe w x • Q₀ w ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ W, Exterior X.F (r/2) W →
        pairing h.fit.one hv θ W X.o (w₀ (y t)) (toSlot r (f t)) = 0 := by
  obtain ⟨f,hf,hi,hr⟩ := mobile_column z D hv hY hc he hk x
  have hb : w₀ (y 0) = (V).base := by
    rw [h₀]
    exact X.F.slice_widen X.stable η θ hw
  have hb' : w₀ (y 0) = s.R.base := by rw [hR]; exact hb
  have hy' : Tendsto y (𝓝 0) (𝓝 X.base) := h₀ ▸ hy.continuousAt
  have ha := ((w₀).analyticAt _).comp hy
  have hw' : Tendsto (w₀ ∘ y) (𝓝 0) (𝓝 (V).base) := by
    rw [← hb]
    exact ha.continuousAt
  refine ⟨f ∘ w₀ ∘ y,?_,?_,?_⟩
  · exact hf.comp_of_eq ha hb'
  · rw [Function.comp_apply,Function.comp_apply,hb',hi]
  filter_upwards [hM,hy'.eventually (Calibration.Parent.Free.magnetic (σ := σ) (k := k₀)
    X hw h.width),hw'.eventually ((V).replaces (k := k₀) hd hg ht sp)] with t hS hm hu
  obtain ⟨S,hS⟩ := hS
  let S' := Calibration.Parent.Seed.Width.widened X hw h.width S
  have hS' := hm S hS
  refine hr _ (Calibration.Gap.invariant S' hS'.similar) ?_
  intro O hO c
  rw [hR]
  exact hu S' hS' O hO _ hz c k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
