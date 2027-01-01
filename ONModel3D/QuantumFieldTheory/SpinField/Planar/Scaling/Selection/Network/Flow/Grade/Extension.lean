module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Extension

/-! A measured physical match and the original detector suffice to extend the more strongly priced table modulo the same stationary ideal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Joint Joint.Arc
open Critical NonGaussian Reference MeasureTheory
open Letter.Packet.Field
open Letter.Period
open Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (scalar complexSeries)
open scoped Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Neutral s) {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : LatticeFamily} {p : RealTest}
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
    (T : Gain H q)

set_option maxHeartbeats 2200000 in
theorem extension (hν : IsFreeBoundaryState betaChi ν) (hL : IsRawField L)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p) (he : Low.Outer v)
    (hG : ∀ M, ∃ D : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Dᵀ = D ∧ D * a.measured M w.increment = (a.measured M w.increment)ᵀ * D ∧
      D.map (Separated.residue a.experiment.zero) = 1)
    (hm : Match B G a.experiment.zero a.inverse (fun M => a.measured M w.increment) X Y η l C)
    (hf : Fit H) (hs : η.val ≤ 1/10) (hv : 0 < b.val) (hbu : b.val < η.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice q v.width i)
    (hC : AnalyticAt ℝ C (Joint.base F H o q η.val))
    (hg : AnalyticAt ℝ g (F.slice o η.width)) (hr : Joint.Arc.Reads a.drift o X η g) :
    T.Extends a.drift Y b := by
  have hη := hv.trans hbu
  let β := b.val / η.val
  have hβ : 0 < β := div_pos hv hη
  have hb : β ≤ 1 := (div_le_one hη).mpr hbu.le
  have hu : b.val = η.val * β := (mul_div_cancel₀ _ hη.ne').symm
  obtain ⟨d⟩ := T.reading G hf
  obtain ⟨ρ,K,R,_,hR⟩ := Joint.exists_response B G η C hC
  obtain ⟨ρ',K',S,_,hS,ht⟩ := exists_driven B d η C hC
  have hS' : ∀ u v, 0 ≤ u → u < v → v ≤ η.val →
      ∀ x ∈ Metric.ball (Joint.base F H o T.sheet u) ρ', ∀ g,
        T.project F (S.map u v x g) = R.map u v (T.project F x) g := by
    rw [hS,hR]
    exact ht
  obtain ⟨J,_,hP,hJ,q₀,hq,hA⟩ := evaluate hm T d R S hη hβ hb hS' hs hu hbu
    a.experiment.flat hX hY hC hR hg hr a.marker (a.marker_normal 1) (fun _ _ => marker_speed a)
  have hn := Joint.increment_analytic H q B l hbu.le
  rw [hu] at hn
  have hh := hn.comp_of_eq ((T.project F).analyticAt _) (T.project_base o _)
  have h' : ∀ M i, (q₀ M).value 0 (fun x => right x i) =
      Speed.Depth.Radial.Magnetic.Word.Profile.reduce a.drift M (scaled H (T.raised Y) b.val i) := by
    intro M i
    simp only [right_apply]
    exact hq M (.inr i)
  obtain ⟨_,_,x,hx,h₀,hI⟩ := Magnetic.period_extension (S.rescale hη) s a w
    (Pi.basisFun ℝ (Fin r)) hβ hb (T.detector hP) (T.detector_base hJ) q₀
    hν hL hp hQ he hh hG hA (g := right) (right.analyticAt _) h'
  refine ⟨x,hx,h₀.trans ?_,hI⟩
  rw [← hu,Joint.base,right_pair]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
