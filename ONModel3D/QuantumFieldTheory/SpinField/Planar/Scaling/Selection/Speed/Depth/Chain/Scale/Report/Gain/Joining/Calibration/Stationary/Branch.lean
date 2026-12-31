module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Reading.Trial
import Mathlib.Tactic.Linarith

/-! Transfer the physical scalar interval to the analytic fixed point.
The same bound and the same positive lower normalization apply to
every sufficiently large compatible channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Network Network.Flow Critical Filter
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Slot (Mass)
open Letter.Period.Magnetic Letter.Period.Magnetic.Report
open Letter.Period.Magnetic.Initial
open Letter.Packet.Field (rebase)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Sensor (step)
open Reference (Reader)
open UniqueCFT.Report (Law)
open Speed.Depth.Chain.Lookup.Symmetry
open Interval.Leg (Cell)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] [Fintype κ]
    {F : Network.Flow.Frame κ} {u q Δ σ a r k δ t b D : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {s : System Q Δ} {g : Initial.Layout F u q} {R : Replacement F u Δ σ}
local notation "Λ" => (A × Tag.Bits)
local notation "P" => (Orbit.project (F := F) (u := u) (bits ρ))
local notation "ℓ" => (R.scalar (Tag.mark : Fin 2 → Λ → ℝ) R.base)

variable {Y : A × Tag.Bits → Mass F u} {T : Reader (A × Tag.Bits)} {c : Spacing} {U : ℝ → Reader (A × Tag.Bits)} {p : Law (A × Tag.Bits)}

theorem branch (C : Reading.Sheet η R g s B) (hr : Represents g η Δ Y (rebase Q c T))
    (hz : ∀ i, p.mean (Tag.mark i) = 0) (ha : 0 < a)
    (hU : Interval.Segment (bits ρ) T p a k δ r U)
    (hV : ∀ y, |y-a| ≤ r → Cell (bits ρ) (rebase Q c (U y)) ∧
      Interval.Leg.coefficient s (rebase Q c (U y)) = y)
    (ht : 0 ≤ t) (htu : t < u) (hb : 1 ≤ b) (hD : 0 < D)
    (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ) :
    ∃ H ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, (∃ l : ℤ, (width m:ℝ) = F.period^l) →
      ∀ K : Reference.Channel (width m) Λ, Meet.Mixing.Interior K → Expansion K Tag.mark Δ D t →
      Interval.Estimate a r (fun y => Interval.Leg.coefficient s (Letter.Packet.Sensor.step Δ K (rebase Q c (U y)))) →
      (∀ y, |y-a| ≤ r → Cell (bits ρ) (Letter.Packet.Sensor.step Δ K (rebase Q c (U y)))) →
      ∃ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m Λ Θ),
        S.η = η ∧ S.mark = Tag.mark ∧ S.r = t ∧ S.clearance = b ∧
        S.op = R ∧ S.weights.Realizes K Tag.mark t ∧
        ∃ W, S.Branch P (P Y) W ∧ ‖W R.base‖ ≤ H ∧ a-r ≤ |ℓ (W R.base)| ∧
          Attracts S P (P Y) W := by
  obtain ⟨Z,hZ⟩ := Reading.start C hr hz ha hU hV
  have h₀ : r < a := hU.small.trans_lt (half_lt_self ha)
  have hu : 0 < u := lt_of_le_of_lt ht htu
  have hh : u ≤ b := by linarith only [g.small,hb]
  obtain ⟨H,hH,hf⟩ := attracting_ready R η Tag.mark Z.trial hU.positive h₀
    (Orbit.project_norm (bits ρ)) g.protect hu g.small ht htu hh hD C.dimension C.pos hs hη
  refine ⟨H,hH,?_⟩
  filter_upwards [hf] with m hm hl K hi he hx hc
  obtain ⟨Θ,f,S,hw,hmark,hq,hb',ho,hk,hsolve⟩ := hm hl K hi he
  have hk' : S.weights.Realizes K S.mark S.r := by rw [hmark,hq]; exact hk
  have hb'' : 1 ≤ S.clearance := by rw [hb']; exact hb
  have hp := Reading.estimate C Z S hU.positive ho hw hb'' hmark hk' hx hc
  refine ⟨Θ,f,S,hw,hmark,hq,hb',ho,hk,?_⟩
  rw [← hZ]
  exact hsolve hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
