module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Anchor.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Assemble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Choice
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Choose the reference cap and the physical constants before the requested stable accuracy and before the multiple of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Filter Real Critical NonGaussian Reference Recovery.Letter WordJet Network
open TreeJet (Baseline Consistent table late late_high Production)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (combine one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Network.Flow.Mark (Book)
open Layout (Readout)
open Meet.Mixing (mean)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {A X : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ α C : ℝ}
    {m : ℕ} {l : Filter ℕ} {T : ℕ → ℕ}
    {K : Channel (width m) (A × Tag.Bits)} {U : ℤ → Expansion ℕ (A × Tag.Bits) X}
    {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)}

local notation "lab" => fun i (u : A × Tag.Bits) => ζ * Tag.mark i u

open Relay.Clock (Fund)
open Relay.Layout (Context)
open Exchange.Cost (Rate)
open Fold.Lag.Puncture.Initial (Stage)
open TreeJet (Measured Transferable StableLaw)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6144

theorem constants (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) (hm : 1 < width m) (hc : Meet.Mixing.Interior K) (ha : Growth ν α C)
    (hu : Exchange.Inputs l T K β q U) (hmark : Expense.Marked β lab)
    (k : ℕ) (ρ : Spacing) :
    Supply κ hν ψ e ξ τ hc hu lab k ρ := by
  unfold Supply
  obtain ⟨Z,hZ,G,hG,θ,hθ,L₁,hL₁,hreal⟩ := Anchor.available (κ := κ) (A := A) hν hf ρ
  obtain ⟨L₂,_,n₂,_,M,hM,hprice⟩ := reference hν hf hζ hm hc ha hu hmark
  obtain ⟨D₁,hD₁,hlabel⟩ := Expense.marker_bound lab
  let E := cap C M D₁ m
  obtain ⟨_,_,_,_,hp⟩ := Rate.choose_small k m E one_pos one_pos one_pos
  refine ⟨Z,hZ,G,hG,θ,hθ,max 1 E+2,by linarith only [le_max_left (1:ℝ) E],
    max L₁ L₂,hL₁.trans (le_max_left ..),?_⟩
  intro b B A₀ C₀ b₀ D₀ a hz hg N hN D hd n₀ c hC σ hσ A₂
  obtain ⟨t,_,_,hl,_,hcap,_,hpow,hfix⟩ := hp 0 (σ/(2*((k:ℝ)+1)))
    (by positivity) (2*(A₂+2))
  obtain ⟨w⟩ := Expense.price ha hm (half_pos t.positive)
  refine ⟨t,w,?_⟩
  have hh := Dilate.higher (l := l) (T := T) hC
  have ht := late_high.comp hh
  filter_upwards [ht.eventually (hreal a.η a.small b m n₀),
    ht.eventually (entrance hm (show 1 ≤ N by omega) n₂ b.unit ρ),
    ht.eventually (Positive.budget t D₀ (Layout.precision_pos a.u) hpow hl),
    ht.eventually (margin t (2*M*(C*(2/(Positive.inner ρ).val)))),
    ht.eventually (Fold.Lag.Puncture.Initial.late w N D₁),
    hprice c hC k t.low t.low_pos] with z hr₀ hroom hslot hpay hlate hcost
      L hL V hV u s₀ htwin hu₀ hquiet x hx J Q hQ htr hs st n p R r F δ h hB hlo hhi
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL
  have he : ∀ S, Profile.base ∘ Profile.test (U ∘ Dilate.layer c) z.1 (-(J:ℤ)) (S := S) =
      mean (q z.1 (-(z.2:ℤ))) S := by
    rw [← Dilate.exact_layer hC z.2]
    exact hu.base _ _
  have hactive := prepare ha h.plan.start.unit_le st hlate (zero_le_one.trans hM) hD₁ hmark
    hlabel hcap hpay hslot htr hs (hcost L hl₂ V hV x hx)
  rw [← hfix]
  refine assemble h he (hZ.trans hz) (zero_le_one.trans hG) hg hslot hactive hroom hlo hhi ?_
  intro i hi
  obtain ⟨g,hr,hy⟩ := hr₀ h hi hB hl₁ hV htwin hu₀ hquiet
  exact ⟨g,hr,hy hQ ζ hζ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
