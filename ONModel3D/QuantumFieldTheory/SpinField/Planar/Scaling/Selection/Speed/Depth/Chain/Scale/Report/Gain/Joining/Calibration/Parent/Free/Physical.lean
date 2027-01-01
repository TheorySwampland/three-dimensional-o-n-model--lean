module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Real

/-! Read the unchanged parent rule on the same stationary branch after repricing. This identity holds for every exterior covered at the parent scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Filter Finset Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open High.Interpret (Stamp)
open Symmetry.Cube (Cover probe)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step zone)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val)
    (hθ : θ.val ≤ 1/10) {k : ℕ}

local notation "V" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val
local notation "R" => reprice (F := X.F) (le_refl u) hw

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {t : ℝ}
    {ρ : Group3 →* Equiv.Perm A}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {S : Step X.F u Δ σ m (A × Tag.Bits) Θ}
    {Y : A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}

theorem physical (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hgap : Δ+2*σ ≤ 3)
    (ho : S.op = (V).replacement g sp k) (he : S.η = θ) (hm : S.mark = Tag.mark)
    (hk : S.weights.Realizes K S.mark S.r) (hb : Carrier.Tier.Respects (bits ρ) K)
    (hc : Meet.Mixing.Interior K) (hclear : 1 < S.clearance) (ht : S.r ≤ t)
    (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U) :
    ∀ᶠ x in 𝓝 X.base, ∀ T : Stamp X.h X.m.a X.o x, X.Observed g k x T → Seed.Width.Preserved X x →
      let o := X.F.put X.o η.width x
      let W := R ∘ U (w x)
      ∀ (b : Gap.Physical.Block X.F m u t) (pad : A × Tag.Bits) (O : Family),
        Symmetry.Cube.Cover X.F u O → ∀ a,
          ∑ j, Gap.Array.extend (zone m t) pad
            (Gap.Array.row (b.test η X.h.fit.one (probe X.h o O)) (fun _ => W)) j *
            (rule hc 0 j).mass a = probe X.h o O (W a) := by
  have hw₀ : Tendsto w (𝓝 X.base) (𝓝 (V).base) := by
    rw [← show w X.base = (V).base from X.F.slice_widen X.stable η θ hw]
    exact (w).continuous.tendsto _
  have hw₁ : Tendsto w (𝓝 X.base) (𝓝 S.op.base) := by rw [ho]; exact hw₀
  have hR := Gap.Release.colors_along (A := A × Tag.Bits) (Θ := Θ) (n := m)
    (k := k) (V) hd g hgap sp
  filter_upwards [magnetic X hw hθ (σ := σ) (k := k),hw₁.eventually hu.2.1,
    hw₁.eventually (Stationary.total hu),hw₀.eventually hR] with x hx hfixed hy hcolors T hT hphys
  intro o W b pad O hO a
  let T' := Seed.Width.widened X hw hθ T
  have hpr := Seed.Width.preserve X hw hθ hphys
  have hmag := hx T hT.magnetic
  have hi := Gap.invariant T' hmag.similar
  have hn : Letter.Period.Magnetic.Recovery.Full.Step.normalized (bits ρ) θ (U (w x)) :=
    ⟨he ▸ hy.1,hy.2⟩
  have hc₀ : Mark.Orbit.project (Report.colors S.mark (U (w x))) = Report.colors S.mark (U (w x)) := by
    rw [hm,← Initial.Orbit.colors_project ρ,hy.2]
  have hr := hcolors T' hmag S ho (U (w x)) hc₀
  have hs := X.F.value_put X.stable η θ hw x
  unfold W o
  rw [reprice_row hw X.h (V).h hs b O (U (w x)),Function.comp_apply,reprice_probe hw X.h (V).h hs]
  exact equilibrium S b (U (w x)) pad hc he ht (V).h _ hi hpr hk hb hclear hn hr hfixed hO a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
