module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Gauge

/-! In the separated quotient the analytic inverse scale controls both the central leg and the leading odd cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word


open Network.Flow.Mark (word token view phi)
open Network.Flow.Slot (shrinkBy)
open Spin (Seed label Prepared)
open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

namespace Fields

variable {a} {α : ℝ} (u : Fields a α) {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)

local notation "χ" => u.charge M
local notation "H" => u.read M φ
local notation "W" => label u.spectrum u.seed


open Network.Flow (Fit Tuning Wide)
open Network.Flow.Mark (Trace Book Center centerWeight)
open Network.Flow.Slot (Gauge Room)
open Letter.Period.Separated (residue)
open Letter.Period.Magnetic.Germ (sample sample_zero)

variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {η : Wide}
    {N : Tuning κ} {o : F.Tables} {x : (Fin r → ℝ) → Network.Table.Map F.Tone}
    {l n : ℕ}

local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Trace.jet a.drift M
local notation "P₀" => Network.Flow.Slot.factor o η ∘ x

set_option maxHeartbeats 1600000 in
theorem jet_factor {c : Book κ} {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    (h : Fit F) (hp : F.Paid N F.bound) (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hg : Gauge o η Δ) (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hd : c.Printed (u.jet M) (dual a M D) F ((τ).diagram o η x)) :
    sample a.drift M P₀ = π₀ (χ F.ratio.val) :=
  by
    have hs := u.projected M
    let p : B →ₐ[ℝ] Q₀ := π₀
    let R₀ : Q₀ →+* ℝ := (residue (M := M) a.experiment.zero).toRingHom
    have hr : ∀ f, R₀ ((τ).take f) = f 0 := sample_zero a.drift M a.experiment.zero
    have hx₁ := u.gauge (J := Q₀) M p (t := τ) (c := c) (D := dual a M D)
      (F := F) (η := η) (o := o) (x := x) (N := N) hs
    have he := hx₁ h hp hm hg hx hx₀ R₀ hr hd
    exact he

set_option maxHeartbeats 1600000 in
omit [Fintype κ] in
theorem jet_center (hg : Gauge o η Δ) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o η.width) (hm : ∃ m : ℤ, F.ends.unit.val = F.period^m)
    (hf : sample a.drift M P₀ = π₀ (χ F.ratio.val)) :
    Center (u.jet M) F.ends.unit (sample a.drift M (centerWeight o η x)) := by
  have hr : residue a.experiment.zero (π₀ (χ F.period)) = F.period^Δ := by
    rw [Letter.Period.Separated.residue_project,charge,Pair.residue_eval,
      Power.character_at _ _ (Smooth.base_one v) u.prepared.base]
  have hc := u.character (J := Q₀) M π₀
  have he := Print.center_unit (M := M) (D := a.drift) («χ» := π₀ ∘ χ) a.experiment.zero
    hg hx hx₀ hm hc hr hf
  change Center (u.jet M) F.ends.unit ((τ).take (centerWeight o η x))
  rw [he]
  have hcenter := u.center (J := Q₀) M π₀ F.ends.unit
  exact hcenter

set_option maxHeartbeats 1600000 in
omit [Fintype κ] in
theorem jet_weights (hg : Gauge o η Δ) (hx : AnalyticAt ℝ x 0)
    (hx₀ : x 0 = F.slice o η.width) (hf : sample a.drift M P₀ = π₀ (χ F.ratio.val))
    (hl : 0 < l) (hd : F.ratio.val^l = b^n) :
    Leading (Network.Flow.Mark.moment (u.jet M)) F.ratio (F.ratio.val^α)
      (sample a.drift M (fun z => (Network.Flow.Slot.factor o η (x z))⁻¹)) ∧
    ∀ k i j, sample a.drift M (fun z => Network.Flow.Slot.factor o η (x z)^(2*k)) *
      view (u.jet M) (Room.far F k i) (phi Q₀ j) = if i = j then 1 else 0 :=
  by
    let p : B →ₐ[ℝ] Q₀ := π₀
    have hv : (τ).take P₀ = p (χ F.ratio.val) := hf
    have hp := u.weights (J := Q₀) M p (t := τ) (F := F) (η := η) (o := o) (x := x)
      (l := l) (n := n) (u.projected M)
    have he := hp hg hx hx₀ hv hl hd
    exact he

end Fields

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
