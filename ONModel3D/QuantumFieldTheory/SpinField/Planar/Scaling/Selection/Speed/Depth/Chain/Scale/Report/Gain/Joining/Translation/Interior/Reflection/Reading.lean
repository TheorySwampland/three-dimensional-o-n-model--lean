module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Actual

/-! The measured stationary arc recovers every legal plain word and every entry of the actual dual matrix, including their whole finite jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection

open Critical Network Network.Flow
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Selection.Letter.Period
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Insertion
open Selection.Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Axis.Mixed (Laws)
open Short.Free (Fields)
open Selection.Return.Local (Projection)
open Selection.Return.Local.Response (Moves lower)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open QFTInfra.Foundation (Point)
open Acceleration.Support (Fiber)
open Acceleration.Start.Transfer (amount)
open scoped Matrix Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {he : Outer v} {z : Selection.Return.Local.Level s he 3} {p : Projection z} {w : Neutral s}
    {α : ℝ} {U : Fields a α} {n M : ℕ} {hn : n ≤ M}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Network.Flow.Frame κ} {o : F.Tables} {N : Tuning κ} {V : Flow.Family → ℝ}
    {η : Wide} {h : Slot.Room F (1/3) η (F.ratio.val^3)}
    {S : F.Solvable τ N r o V} {ξ : (Fin r → ℝ) → Table.Map F.Tone}
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M)}
    (b : Station p w U hn φ ψ h S ξ W)
    {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (hψ : Acceleration.Start.Realization.Probe.Sampled γ ψ)
    {O : Flow.Family} {x y : Point 2} {σ : Spacing}

open Network.Flow.Mark (Book)
open Network.Flow.Room (Proper)
open Selection.Letter.Period.Magnetic.Short.Free.Fields (pairAt)
open Acceleration.Start.Realization
open Acceleration.Start.Realization.Response (Matches)
open Acceleration.Start.Contact (raw)
local notation "π₁" => AlgHom.comp (Subalgebra.val (realForm n)) (Separated.evaluate hn φ)
local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "χ" => (Φ) ∘ U.charge (M+1)
local notation "F₁" => U.read (M+1) Φ
local notation "K₁" => density p w U ψ (velocity a ψ)
local notation "D₁" => b.sheet.dual
local notation "R₁" => Flow.Joint.Density.word a.drift M (π₁) o η ξ
local notation "r₀" => raw F o η (ξ ∘ γ)

set_option maxHeartbeats 3100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

include b hψ in
theorem sampled_lower : Probe.Sampled γ φ := by
  intro f g hg
  rw [b.agrees,hψ hg]
  exact Probe.jet_project

include b in
theorem stationary_denominator (ht : Units F O x σ) :
    R₁ (Network.Flow.Frame.couple σ σ) = χ σ.val * χ σ.val := by
  have hs : U.Scales (M+1) Φ :=
    Recovery.Local.Link.scales U (hn.trans (Nat.le_succ M)) (Selection.Return.Local.Response.lower a (M+1) ψ)
  rw [b.sheet.book.state_eq (F₁) b.sheet.dual b.lower_print ht.base.legal ht.base.tuned,
    b.sheet.book.plain (F₁) b.sheet.dual h.fit ht.base.legal (Network.Flow.Frame.couple_plain _ _)]
  exact U.couple (M+1) Φ hs σ σ

include b in
theorem denominator_ne (ht : Units F O x σ) :
    Flow.Mark.datum o η ξ (Network.Flow.Frame.couple σ σ) 0 ≠ 0 := by
  have hu := (U.character (M+1) Φ).unit σ.property
  have he : IsUnit (R₁ (Network.Flow.Frame.couple σ σ)) := by
    rw [stationary_denominator b ht]
    exact hu.mul hu
  have hv (q : Separated.Quotient a.drift M) :
      Jet.constant ℂ n (π₁ q) = (Separated.residue a.experiment.zero q : ℂ) := by
    obtain ⟨q,rfl⟩ := Separated.project_surjective a.drift M q
    rw [Separated.residue_project]
    exact Letter.Period.constant_project a.experiment.zero φ q
  have hh := (he.map (Jet.constant ℂ n)).ne_zero
  rw [Flow.Joint.Density.word,hv,Germ.sample_zero a.drift M a.experiment.zero] at hh
  exact fun he => hh (by rw [he,Complex.ofReal_zero])

include b hγ h₀ hψ

theorem moment_curve (hw : Proper F O) (hp : Plain O) :
    Matches (fun t => r₀ t O) (Flow.Mark.moment (F₁) O) := by
  have he : R₁ O = Flow.Mark.moment (F₁) O := by
    rw [b.sheet.book.state_eq (F₁) b.sheet.dual b.lower_print hw.legal hw.tuned,
      b.sheet.book.plain (F₁) b.sheet.dual h.fit hw.legal hp]
    rfl
  rw [← he]
  exact Response.word hn hγ h₀ (sampled_lower b hψ) b.sheet.analytic o η O

theorem dual_curve (i j : κ) :
    Matches (fun t => S.twin.form (r₀ t) (i,j)) (Book.entry D₁ i j) := by
  have he : π₁ (Flow.Joint.Density.read o η ξ a.drift M S.twin (i,j)) =
      Book.entry D₁ i j := congrArg (fun m => m i j) b.dual
  rw [← he]
  exact Response.symbol hn hγ h₀ (sampled_lower b hψ) b.sheet.analytic b.base S.twin (i,j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
