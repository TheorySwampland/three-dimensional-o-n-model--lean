module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence

/-! The magnetic Markov property translates all nonnegative trace times together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae Realization)
open Planar.Recovery.Plane.Embedding (translation)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip clip_eq abs_clip abs_clip_le continuous_clip)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u v : space Q}

open Axis.Margin.Sequence (timePull timePull_apply timePull_future project_timePull)
open Planar.Recovery.Plane (stationary futureSpace supported future)
open Planar.Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Annulus (move_add move_zero)

def reading (T : Traces hm) (L : Fin n → Letter) (s : Fin n → ℝ) (ω : Field 2) : ℂ :=
  ↑(∏ i, T.read (L i).color (L i).level (L i).point.2 (move (Pi.single 0 (s i)) ω) : ℝ)

theorem reads_project {X : Lp ℂ 2 Q.toMeasure} (hX : ⇑X =ᵐ[Q.toMeasure] reading T L s) :
    Reads T L s (project Q X) := by
  intro w
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX] with ω hω
  rw [RCLike.inner_apply,hω,mul_comm]
  rfl

variable {z : Spacing → Spacing} {a : ℕ → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS ha hl

include hp hQ in
theorem reading_memLp (T : Traces hm) (L : Fin n → Letter) (s : Fin n → ℝ) :
    MemLp (reading T L s) 2 Q.toMeasure :=
  Complex.ofRealCLM.comp_memLp' (Axis.MagneticNet.product_memLp hν hS ha hl hp hQ hm T L s)

include hn

private theorem trace_future (T : Traces hm) (b : Letter) {d : ℝ} (hd : 0 ≤ d) :
    AEStronglyMeasurable[info future]
      (fun ω => (T.read b.color b.level b.point.2 (move (Pi.single 0 d) ω) : ℂ)) Q.toMeasure := by
  let v := T.vector b.color b.level b.point.2
  have hv := supported hν hS ha hl hn v.property
  have he := T.real b.color b.level b.point.2
  rcases hd.eq_or_lt with rfl | hd
  · simp only [Pi.single_zero,move_zero]
    exact (mem_lpMeas_iff_aestronglyMeasurable.mp hv).congr he
  have ht := timePull_future hν hS ha hl hd hv
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp ht).congr
    ((timePull_apply hν hS ha hl d v.val).trans
      ((stationary hν hS ha hl (Pi.single 0 d)).quasiMeasurePreserving.ae_eq_comp he))

theorem reading_future (T : Traces hm) (L : Fin n → Letter) {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    AEStronglyMeasurable[info future] (reading T L s) Q.toMeasure := by
  let F (i : Fin n) (ω) := (T.read (L i).color (L i).level (L i).point.2
    (move (Pi.single 0 (s i)) ω) : ℂ)
  have he : reading T L s = ∏ i, F i := by
    funext ω
    rw [reading,Complex.ofReal_prod,Finset.prod_apply]
  rw [he]
  suffices ∀ I : Finset (Fin n), AEStronglyMeasurable[info future]
      (∏ i ∈ I, F i) Q.toMeasure from this _
  intro I
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact aestronglyMeasurable_const
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi]
    exact (trace_future hν hS ha hl hn T (L i) (hs i)).mul ih

include hp hQ

theorem Reads.shift (hu : Reads T L s u) (hs : ∀ i, 0 ≤ s i) {d : ℝ} (hd : 0 < d) :
    Reads T L (fun i => d + s i) (translation hν hS ha hl (Pi.single 0 d) u) := by
  have hm' := reading_memLp hν hS ha hl hp hQ T L s
  let X := hm'.toLp _
  have hX : ⇑X =ᵐ[Q.toMeasure] reading T L s := hm'.coeFn_toLp
  have hf : X ∈ futureSpace Q := mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((reading_future hν hS ha hl hn T L hs).congr hX.symm)
  rw [hu.unique (reads_project hX),← project_timePull hν hS ha hl hn hd hf]
  apply reads_project
  filter_upwards [timePull_apply hν hS ha hl d X,
    (stationary hν hS ha hl (Pi.single 0 d)).quasiMeasurePreserving.ae_eq_comp hX] with ω hω he
  refine hω.trans (he.trans ?_)
  simp only [Function.comp_apply,reading,move_add,← Pi.single_add,add_comm d]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
