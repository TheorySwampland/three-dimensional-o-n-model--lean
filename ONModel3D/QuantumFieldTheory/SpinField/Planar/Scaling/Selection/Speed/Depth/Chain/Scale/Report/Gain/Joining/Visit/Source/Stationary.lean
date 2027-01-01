module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Exact

/-! Use the same matrix and point readings at every stationary width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template

open Critical Network Filter Flow
open Eliminate (low Label realize)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open ContinuousLinearMap (adjoint)
open scoped Ring InnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (p : Template s e u y R A b j c d)

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty B] {m r' : ℕ} {v : Letter.Packet.Field.Model Q Δ m B}
    {s₀ : Setup v r'}
    {a : StationaryCoordinates v.K s₀.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s₀.dynamics.Q) v.q s₀.dynamics.F}
    {α : ℝ} {w : Short.Free.Fields a α}
    {K : Type} [Fintype K] {F : Frame K} {o : F.Tables} {η : Wide}
    (x : Grade.Survey w o η)

open Letter.Stationary (Generates)
open Letter.Period.Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open Radial.Magnetic.Word.Contact (stationaryPoint stationary_realization)
open Radial.Magnetic.Word.Layer (load)
open Stress (magneticExtension)
open Flow.Mark (gram)

variable {σ : Type} [Fintype σ] {g : σ → (Fin r' → ℝ) → ℝ}
    {D : Module.End (MvPowerSeries (Fin r') ℝ) (κ → MvPowerSeries (Fin r') ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin r') ℝ} {γ : Wide}
    {Z : (Fin r' → ℝ) → Table.Map p.frame.Tone}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem stationary_points {M : ℝ} (h : Ready s e c d A M)
    (hd : ∀ y, gram p.frame w.form (D y) = y) (hp : p.book.Printed w.form D p.frame Y)
    (hi : Generates (fun i => complexSeries (Fin r') (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : AnalyticAt ℝ Z 0)
    (hm : ∀ t, complexSeries _ (scaled p.frame Y γ.val t) - scalar (fun z => Z z t) ∈
      forceIdeal (fun i => complexSeries (Fin r') (a.drift i))) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 →
      (magneticExtension (x.kernel z)).IsConformal (fun _ => x.exponent z) →
      ∀ β ≥ γ.val, ∀ t, ∃ v : Radial.Magnetic.Word.Contact.Realization p.book t,
        v.point = stationaryPoint (x.kernel z) (x.exponent z) p.book t ∧
        p.frame.widen γ.val β (Z z) t = (Radial.Magnetic.Word.Layer.load p.frame β t)⁻¹ * v.value := by
  have hu := x.unit p.result.valid p.result.control.unit
  have ht := x.physical.widened (η := γ) hu hd hp hi hg a.experiment.zero hz hm
  filter_upwards [ht,x.reads hi hg,(x.physical.dual hu).1,p.gates x h]
    with z ht hr hi hb he hc β hβ t
  have hL := (hr he hc).law_eq hc
  have hk := ht he β hβ t
  rw [hL] at hk hi
  obtain ⟨v,hv,hw⟩ := stationary_realization hc p.book_ends hi hb t
  exact ⟨v,hv,by rw [hw,hk]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template
end
