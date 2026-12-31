module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power
import Mathlib.Tactic.Linarith

/-! On the synchronized ternary sequence the two physical estimates
suffice to construct the attracting magnetic branch, with an analytic
initial graph and a common bound independent of the parent scale. -/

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

open MeasureTheory
open Meet.Restart.Tagged (reader)
open Gain.Ladder (tri tri_top width_tri)
open Gain.Carrier.Common (HarmonicStart)

variable {κ A J : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    {F : Network.Flow.Frame κ} {u Δ σ a r k δ b ξ ε d : ℝ} {η : Wide}
    {Q : FieldLaw 2} {B l v w : ℕ} {ρ : Group3 →* Equiv.Perm A}
    {s : System Q Δ} {R : Replacement F u Δ σ} {c : Spacing}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Tag.Gain}
    {f : Piece.Row l v → RealTest} {ψ : RealTest} {g : J → RealTest}
    {T : Tag.Vector (Piece.Row l v) → Law A}
    {D : (Tag.Slot (Piece.Row l v) J → ℝ) → Law (A × Tag.Bits)}
    {U : ℝ → Reader (A × Tag.Bits)}

local notation "Λ" => (A × Tag.Bits)
local notation "P" => (Orbit.project (F := F) (u := u) (bits ρ))
local notation "ℓ" => (R.scalar (Tag.mark : Fin 2 → Λ → ℝ) R.base)

theorem packet (p : Support ψ f g D) (h : Tag.Fits ν ε f T e d) (hT : HarmonicStart T)
    (ha : 0 < a)
    (hU : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) a k δ r U)
    (hV : ∀ y, |y-a| ≤ r → Cell (bits ρ) (rebase Q c (U y)) ∧
      Interval.Leg.coefficient s (rebase Q c (U y)) = y)
    {G : Initial.Layout F u p.inner} (C : Reading.Sheet η R G s B)
    (htu : p.outer < u) (hb : 1 ≤ b)
    (hΔ : 0 < Δ) (hs : Δ+4*σ < 3/2) (hη : Placement.loss F η.val ≤ σ)
    (hw : 0 < w) (hp : F.period = (3:ℝ)^w) :
    ∃ Y : ℝ → Λ → Mass F u, AnalyticAt ℝ Y Δ ∧
      (∀ z, ∑ t, Y z t = Report.vacuum F u η) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G η z (Y z) (rebase Q c (reader h ψ ξ))) ∧
      ∃ H ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
      let m := tri (w*j)
      let K := Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D
      let Γ := Letter.Packet.Sensor.step Δ K
      Interval.Estimate a r (fun y => Interval.Leg.coefficient s (Γ (rebase Q c (U y)))) →
      (∀ y, |y-a| ≤ r → Cell (bits ρ) (Γ (rebase Q c (U y)))) →
      ∃ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m Λ Θ),
        S.η = η ∧ S.mark = Tag.mark ∧ S.r = p.outer ∧ S.clearance = b ∧
        S.op = R ∧ S.weights.Realizes K Tag.mark p.outer ∧
        ∃ W, S.Branch P (P (Y Δ)) W ∧ ‖W R.base‖ ≤ H ∧ a-r ≤ |ℓ (W R.base)| ∧
          Attracts S P (P (Y Δ)) W := by
  obtain ⟨Y,hY,ht,he⟩ := tagged G η C.pos hΔ (by linarith only [C.pos,hs]) hη Q c h hT
    (p.inside _) ξ
  have hy := he Δ (by simpa only [sub_self,abs_zero] using C.pos.le)
  obtain ⟨H,hH,hf⟩ := branch C hy (Interval.Leg.initial_background h ψ ξ)
    ha hU hV p.outer_mem.1.le htu hb p.positive hs hη
  have hw' : Tendsto (fun j : ℕ => w*j) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i hw) tendsto_id
  refine ⟨Y,hY,ht,he,H,hH,?_⟩
  filter_upwards [hw'.eventually (tri_top.eventually hf)] with j hj
  have hl : (width (tri (w*j)):ℝ) = F.period^(j:ℤ) := by
    rw [width_tri,Nat.cast_pow,Nat.cast_ofNat,hp,zpow_natCast,pow_mul]
  exact hj ⟨j,hl⟩ _ (Chain.Lookup.interior ψ f g _ _ D) (p.expansion _ Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
