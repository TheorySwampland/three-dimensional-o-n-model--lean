module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Left
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Extension

/-! Use the same first detector, period equations and representative to obtain all cylinder jets. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint Joint.Arc
open Critical NonGaussian Reference
open Letter.Packet.Field
open Letter.Period
open Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open scoped Matrix

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Neutral s) {ν : Collision.State} {L : LatticeFamily} {p : RealTest}
    {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] [Nonempty τ]
    {σ₁ σ₂ : Type} [Fintype σ₁] [MeasurableSpace σ₁] [DiscreteMeasurableSpace σ₁]
    [Fintype σ₂] [MeasurableSpace σ₂] [DiscreteMeasurableSpace σ₂]
    {N : Tuning κ} {U : Tuning τ} {V W : Family → ℝ}
    {F : Frame κ} {H : Frame τ} {o : F.Tables} {q : H.Tables}
    {B : F.Solvable σ₁ N r o V} {G : H.Solvable σ₂ U r q W}
    {X Y : Family → MvPowerSeries (Fin r) ℝ} {η b : Wide} {l : ℕ}
    {C : Space F H → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    {g : Table.Map F.Tone → Fin r → ℝ}

open Speed.Depth.Radial.Magnetic
set_option maxHeartbeats 3600000 in
theorem actual_cylinders (hν : IsFreeBoundaryState betaChi ν) (hL : IsRawField L)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p) (he : Low.Outer v)
    (hG : ∀ M, ∃ D : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Dᵀ = D ∧ D * a.measured M w.increment = (a.measured M w.increment)ᵀ * D ∧
      D.map (Separated.residue a.experiment.zero) = 1)
    (hm : Match B G a.experiment.zero a.inverse (fun M => a.measured M w.increment) X Y η l C)
    (hs : η.val ≤ 1/10) (hv : 0 < b.val) (hbu : b.val < η.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice q v.width i)
    (hC : AnalyticAt ℝ C (Joint.base F H o q η.val))
    (hD : Magnetic.Recovery.Full.Registered a o X η) :
    ∃ c Z, Trace.TableData a.drift
      (MvPowerSeries.subst a.inverse ∘ Letter.Center.Test.words v.estimates s.dynamics.Q) c Z := by
  have hη := hv.trans hbu
  let β := b.val / η.val
  have hβ : 0 < β := div_pos hv hη
  have hb : β ≤ 1 := (div_le_one hη).mpr hbu.le
  have hu : b.val = η.val * β := (mul_div_cancel₀ _ hη.ne').symm
  obtain ⟨g,hg,hr⟩ := hD.detector
  obtain ⟨ρ,K,R,_,hR⟩ := Joint.exists_response B G η C hC
  let T := unitGain H q
  have hS : ∀ u v, 0 ≤ u → u < v → v ≤ η.val →
      ∀ x ∈ Metric.ball (Joint.base F H o T.sheet u) ρ, ∀ y,
        T.project F (R.map u v x y) = R.map u v (T.project F x) y := by
    intro u v _ _ _ x _ y
    rw [show T = unitGain H q from rfl,unit_project,unit_project]
  obtain ⟨J,_,hP,hJ,q₀,hz,hq,hA⟩ :=
    enriched_evaluate hm T (unitReading G.response) R R hη hβ hb hS hs hu hbu
      a.experiment.flat hX hY hC hR hg hr a.marker (a.marker_normal 1) (fun _ _ => marker_speed a)
  have hn := Joint.increment_analytic H q B l hbu.le
  rw [hu] at hn
  have hh := hn.comp_of_eq ((T.project F).analyticAt _) (T.project_base o _)
  obtain ⟨ho,ht⟩ := Magnetic.packet_period (R.rescale hη) s a w (Pi.basisFun ℝ (Fin r))
    hβ hb (T.detector hP) (T.detector_base hJ) q₀ hν hL hp hQ he hh hG hA
  obtain ⟨f,L₀,h₀,C₀,h₁,hf,heq⟩ := hD.first B.steady hbu.le T.sheet (T.raised Y)
    (fun M => (q₀ M).value 0) hz hq
  have hf' : ∀ i, Letter.Strip.Geometric (f i) (Joint.base F H o T.sheet (η.val*β)) L₀ (C₀ i) :=
    by rw [← hu]; exact hf
  exact Magnetic.actual_table (R.rescale hη) (Pi.basisFun ℝ (Fin r)) a hβ hb
    (T.detector hP) (T.detector_base hJ) q₀ ho (discrete ht) h₀ h₁ hf' heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
