module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Force

/-! Extend the first slot of the same joint period experiment and spend its width surplus on the selected gain. -/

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

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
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

open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open Speed.Depth.Chain.Scale.Cap.Physical (force_sample)
set_option maxHeartbeats 3600000 in
theorem first_extension (hν : IsFreeBoundaryState betaChi ν) (hL : IsRawField L)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p) (he : Low.Outer v)
    (hG : ∀ M, ∃ D : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Dᵀ = D ∧ D * a.measured M w.increment = (a.measured M w.increment)ᵀ * D ∧
      D.map (Separated.residue a.experiment.zero) = 1)
    (hm : Match B G a.experiment.zero a.inverse (fun M => a.measured M w.increment) X Y η l C)
    (hs : η.val ≤ 1/10) (hv : 0 < b.val) (hbu : b.val < η.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled H Y v.val i) = H.slice q v.width i)
    (hC : AnalyticAt ℝ C (Joint.base F H o q η.val))
    (hD : Magnetic.Recovery.Full.Registered a o X η)
    (t : Gain F o) {θ : Wide} (hprice : Real.log t.a ≤ θ.val - b.val) :
    t.Extends a.drift X θ := by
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
  obtain ⟨J,_,hP,hJ,q₀,_,hq,hA⟩ :=
    enriched_evaluate hm T (unitReading G.response) R R hη hβ hb hS hs hu hbu
      a.experiment.flat hX hY hC hR hg hr a.marker (a.marker_normal 1) (fun _ _ => marker_speed a)
  have hn := Joint.increment_analytic H q B l hbu.le
  rw [hu] at hn
  have hh := hn.comp_of_eq ((T.project F).analyticAt _) (T.project_base o _)
  have h' : ∀ M i, (q₀ M).value 0 (fun v => left v i) =
      reduce a.drift M (scaled F X b.val i) := by
    intro M i
    simp only [left_apply]
    exact hq M (.inl i)
  obtain ⟨_,_,x,hx,h₀,hI⟩ := Magnetic.period_extension (R.rescale hη) s a w
    (Pi.basisFun ℝ (Fin r)) hβ hb (T.detector hP) (T.detector_base hJ) q₀
    hν hL hp hQ he hh hG hA (g := left) (left.analyticAt _) h'
  have hbase : x 0 = F.slice o b.width := by
    refine h₀.trans ?_
    rw [← hu,Joint.base,left_pair]
    rfl
  let y := t.upgrade b θ hprice ∘ x
  have hy : AnalyticAt ℝ y 0 := ((t.upgrade b θ hprice).analyticAt _).comp hx
  refine ⟨y,hy,?_,fun i => (Realizes.of_sample
    (p := scaled F (t.raised X) θ.val i) (Z := a.drift)
    (f := fun z => y z i) (((Table.eval i).analyticAt _).comp hy) ?_).2⟩
  · rw [show y 0 = t.upgrade b θ hprice (x 0) from rfl,hbase,t.upgrade_base b θ hprice B.steady]
  intro M
  exact (t.upgrade_sample b θ hprice hx (fun i => force_sample a.experiment.zero (hI i) M) i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
