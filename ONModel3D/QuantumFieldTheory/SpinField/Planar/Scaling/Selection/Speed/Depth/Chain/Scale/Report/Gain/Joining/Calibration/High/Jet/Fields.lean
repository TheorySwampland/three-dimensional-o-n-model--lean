module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Jet.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Stationary

/-! Build the local substitution from the printed stationary fields on the high chart. -/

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

theorem origin_diagram {ι R : Type} [Fintype ι] [CommRing R] [Algebra ℝ R]
    (t : Mark.Trace ι R) {z : (ι → ℝ) → W} (hz : AnalyticAt ℝ z 0) (w : Family) :
    t.diagram o η (X.origin hd ∘ z) w =
      (X.m.a⁻¹)^count w.2 • t.diagram X.o η z w := by
  have he : Mark.datum o η (X.origin hd ∘ z) w =
      fun p => (X.m.a⁻¹)^count w.2 * Mark.datum X.o η z w p := by
    funext p
    simp only [Mark.datum,Function.comp_apply,X.put_origin,ordinaryTable,value_unweight]
  rw [Mark.Trace.diagram,he,t.const_mul _ (Mark.datum_analytic X.o η hz w),Algebra.smul_def]
  rfl

include hd ht in
set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem field_substitute
    (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = X.base)
    (he : X.F.ends = b.ends)
    (hi : Mark.Orbit.Invariant b J)
    (hd₀ : ∀ z, Mark.gram X.F (W₀.jet M) (Fields.dual a M D z) = z)
    (hp : b.Printed (W₀.jet M) (Fields.dual a M D) X.F
      (fun w => (X.m.a⁻¹)^count w.2 • (φ).diagram X.o η y w))
    (hl : 0 < l) (hr : X.F.ratio.val^l = (width m:ℝ)^j) (hk : 0 < k) :
    Letter.Period.Magnetic.Recovery.Full.Substitute hn ψ (X.replacement hg sp k) y X.h
      (Letter.Period.Magnetic.Recovery.exteriorRead hn ψ X.h.fit.one X.h.upper η X.o y) := by
  have hx := (X.origin_analytic hd (y 0)).comp hy
  have hx₀ : x 0 = X.F.slice o η.width := by rw [Function.comp_apply,hy₀,X.origin_base]
  have pr : b.Printed (W₀.jet M) (Fields.dual a M D) X.F ((φ).diagram o η x) := by
    rw [funext (X.origin_diagram hd (φ) hy)]
    exact hp
  have hw := X.window sp hd hg ht
  have hf := W₀.jet_factor M X.h.fit X.valid.paid X.c.lattice hw.gauge hx hx₀ pr
  obtain ⟨h₁,h₂⟩ := W₀.jet_weights M hw.gauge hx hx₀ hf hl hr
  have hc := W₀.jet_center M hw.gauge hx hx₀ X.c.lattice hf
  have hs := W₀.projected M
  refine X.jet_substitute hd hn ψ hg ht sp k hy hy₀ (fun O ho c t I => ?_)
  exact Mark.Book.sample_orbit (X.lower ht) X.c hw hx hx₀ he hd₀ (W₀.similarity M _ hs)
    hi (W₀.keeps M _) X.valid.paid (W₀.parity M _) (W₀.dilation M _ hs _) pr h₁ hk
    (h₂ k) hc ho I c t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
