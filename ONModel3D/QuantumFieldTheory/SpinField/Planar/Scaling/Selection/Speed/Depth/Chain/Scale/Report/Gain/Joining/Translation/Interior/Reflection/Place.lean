module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Scale

/-! Each reflected template has a single fixed unit for its real row evaluation, throughout a ball about the inversion point. -/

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

open Network.Flow.Joint.Density (atPlace)
open Short (locations)
local notation "T₁" => RingHom.mapMatrix (Separated.along hn φ) W *ᵥ velocity a ψ
local notation "P₁" => atPlace η ξ a.drift M (π₁) (T₁) S.density
local notation "v₀" => imageWord O x σ

variable (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a (M+1) ψ))
    (ht : Units F O x σ)

include b ht hl

theorem placed (hy : QFTInfra.Foundation.radius y ≤ σ.val) :
    K₁ v₀ y = (σ.val^3)⁻¹ • P₁ (v₀,(y,σ)) := by
  have he := Acceleration.Start.Physical.normalized (b.actual 0 hl)
    (ht.sound h.fit b.sheet.placement b.ample.ample hy)
  have hh : Flow.Mark.Interior v₀ := Flow.Mark.plain_interior h.fit ht.proper.legal image_plain
  have hn' : ∀ i, locations v₀ i ≠ y := by
    intro i h₁
    have hp := ht.distance h.fit.one hy i
    change 16*F.protect*σ.val < QFTInfra.Foundation.radius (locations v₀ i - y) at hp
    rw [h₁,Room.radial_zero] at hp
    exact (mul_pos (mul_pos (by norm_num) h.fit.pos) σ.property).not_gt hp
  rw [he,Insertion.Chain.field_plain b.sheet.book F₁ b.sheet.dual 0
    (Insertion.Chain.pulse K₁) image_plain]
  exact (Insertion.Chain.pulse_word K₁ (fun {_ _} h =>
    Letter.Period.Magnetic.Recovery.Local.Word.exchange p w U ψ (velocity a ψ) h) y hh hn').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Reflection
end
