module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Base

/-! Choose the short detector while retaining the local moment representation at every nearby dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Critical MeasureTheory NonGaussian Stress
open Gain.Ladder (tri width_tri)
open Equator.Rigid (normalizedKernel)
open Stress.Fusion.Odd (Full)
open scoped Classical Topology

namespace Bare.Rooted.Stable

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X₀ : Supply κ Q Δ p d u η) {w l k M : ℕ}
    {H σ ε T : ℝ} {book : Flow.Mark.Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {p₀ ψ : RealTest} {c : Spacing} {e : Tag.Gain} {i j n : ℕ}
    {f : Piece.Row i j → RealTest} {R : Tag.Vector (Piece.Row i j) → Law A}
    {d₀ : ℝ} {h : Tag.Fits ν ε f R e d₀} {hψ : Stair.Interior ψ}
    {ρ : Group3 →* Equiv.Perm A} {ξ θ₀ δ₀ τ α γ t η₀ : ℝ}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Letter.Packet.Field (rebase)
open Reference (Reader)
open Meet.Restart.Tagged (reader)
open Gain.Carrier.Common (HarmonicStart)

variable {c₁ r₁ k₁ δ₁ : ℝ} {V : ℝ → Reader (A × Tag.Bits)}

theorem certified_base (sp : Flow.Spectrum Q Δ) (hσ : 0 < σ) (hs : Δ+4*σ < 3/2)
    (hgap : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hfull : Full (normalizedKernel Q) Δ)
    (P₀ : Calibration.Stationary.Support ψ f g D)
    (hT : HarmonicStart R) (hc : 0 < c₁)
    (hV : Interval.Segment (bits ρ) (reader h ψ ξ) ((reader h ψ ξ).law 0) c₁ k₁ δ₁ r₁ V)
    (hv : ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (rebase Q c (V y)) ∧
      Interval.Leg.coefficient sp.system (rebase Q c (V y)) = y)
    (haux : ∀ᶠ j in atTop, let m := tri (w*j)
      let Γ := Letter.Packet.Sensor.step Δ (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      Interval.Leg.Evidence hν hS p₀ Q Δ c h hψ ρ ξ θ₀ δ₀ τ α γ t g D η₀ σ m ∧
      Interval.Estimate c₁ r₁
        (fun y => Interval.Leg.coefficient sp.system (Γ (rebase Q c (V y)))) ∧
      ∀ y, |y-c₁| ≤ r₁ → Interval.Leg.Cell (bits ρ) (Γ (rebase Q c (V y))))
    (hp : X₀.F.period = (3:ℝ)^w) (hlong : X₀.F.long = 1)
    (hd : 3 ≤ d) (hk : 0 < k) (hu : P₀.inner < u) (htu : P₀.outer < u)
    (he : X₀.F.ends = book.ends) (hi : Flow.Mark.Orbit.Invariant book ℝ)
    (hθ : θ.val ≤ 1/10) (hl : Placement.loss X₀.F θ.val ≤ σ) :
    ∃ (G : Initial.Layout X₀.F u P₀.inner) (hg : Supply.Gap σ Q Δ d)
      (Y : ℝ → A × Tag.Bits → Mass X₀.F u),
      AnalyticAt ℝ Y Δ ∧ (∀ z, ∑ a, Y z a = Report.vacuum X₀.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Moving.Certified G θ z (Y z) (rebase Q c (reader h ψ ξ))) ∧
      ∀ᶠ j in atTop, let m := tri (w*j)
        let X := X₀.atWidth θ hθ
        ShortBranch X₀ (Letter.Period.Magnetic.Recovery.Local.Start.initial X.h X.c c₁ Δ)
          (X.replacement hg sp k) ρ (Orbit.project (bits ρ) (Y Δ)) θ P₀.outer
          (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) := by
  have hx : 0 < w := Nat.pos_of_ne_zero fun hh => X₀.F.period_gt.ne' (hp.trans (by rw [hh,pow_zero]))
  have hg : Supply.Gap σ Q Δ d := ⟨hσ,by linarith only [hd,hs,hσ],hgap⟩
  obtain ⟨G⟩ := Initial.layout X₀.h.fit.one X₀.h.upper P₀.inner_mem.1 hu
  obtain ⟨l,hl',h₁⟩ := ((eventually_gt_atTop 0).and haux).exists
  obtain ⟨L⟩ := observed_sheet X₀ h₁.1 (Nat.mul_pos hx hl') hp hd sp hg hs hθ hl hfull he hi hk G
  obtain ⟨Y,hY,ht,hr⟩ := Moving.tagged G θ L.pos sp.positive (by linarith only [hσ,hs]) hl Q c h hT
    (P₀.inside _) ξ
  have hy := hr Δ (by simpa only [sub_self,abs_zero] using hσ.le)
  obtain ⟨Z,hZ⟩ := Reading.start L hy.original (Interval.Leg.initial_background h ψ ξ) hc hV hv
  have hstart := Letter.Period.Magnetic.Recovery.Local.Start.observed (A := A) L X₀.c
    (fun i => (X₀.atWidth θ hθ).leg sp hg k i) c₁
  have ht₀ := short_uniform X₀ _ sp hσ hs hl hV.positive
    (hV.small.trans_lt (half_lt_self hc)) P₀.outer_mem.1.le htu P₀.positive hstart L Z ρ
  obtain ⟨hz,hp₀⟩ := levels X₀ (period_width X₀ hp) 0
  refine ⟨G,hg,Y,hY,ht,hr,?_⟩
  filter_upwards [hz.eventually ht₀,hp₀,haux,eventually_gt_atTop 0] with j hj hpow hq hj'
  have hm := ternary_level X₀ hp (show 0 < 0+j by omega)
  rw [hlong,one_mul,zero_add] at hm
  rw [zero_add,hm] at hj hpow
  erw [← hZ]
  exact hj hpow _ (Chain.Lookup.interior ψ f g _ _ D) (P₀.expansion _ Δ) hq.2.1 hq.2.2

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
