module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Path.Centre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Conjugation.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding

/-! The magnetic inclusion respects the real structures of both planes.
This follows at every lattice scale because sampling is the adjoint of
the real inclusion of functions of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path

open Critical Filter MeasureTheory NonGaussian
open Planar.Recovery.Plane (space planeSpace project Realization face_le)
open Planar.Recovery.Plane.Embedding
open Equator.Loop.Time
open Rigid.Special.Axis.Dilation
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology ComplexConjugate

def recordStar (Q : FieldLaw 2) : Conjugation (space Q) :=
  Reality.restrict (Reality.square Q.toMeasure) (planeSpace Q) fun f hf => by
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hf ⊢
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hf).congr (Reality.square_ae _ f).symm

theorem recordStar_project (Q : FieldLaw 2) (x : Lp ℂ 2 Q.toMeasure) :
    (recordStar Q).act (project Q x) = project Q ((Reality.square Q.toMeasure).act x) :=
  Subtype.ext (Reality.project _ (planeSpace Q) (fun f hf => ((recordStar Q).act ⟨f,hf⟩).property) x)

theorem pull_real {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} {s : Ξ → Ω} (hs : MeasurePreserving s ρ ν) (f : Lp ℂ 2 ν) :
    (Reality.square ρ).act (pull hs f) = pull hs ((Reality.square ν).act f) := by
  apply Lp.ext
  refine (Reality.square_ae _ _).trans ?_
  refine EventuallyEq.trans ?_ ((Lp.coeFn_compMeasurePreserving _ hs).trans
    (hs.quasiMeasurePreserving.ae_eq_comp (Reality.square_ae _ f))).symm
  filter_upwards [Lp.coeFn_compMeasurePreserving f hs] with x hx
  exact congrArg (starRingEnd ℂ) hx

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))

theorem lattice_star (x : space Q) (n : ℕ) :
    (Reality.whole ν).act ((lattice r x).val n) =
      (lattice r ((recordStar Q).act x)).val n := by
  have hh : Reality.Real (Reality.whole ν) (Reality.square ρ)
      (insert (r.mesh n) face_le).toContinuousLinearMap := fun f => pull_real _ f.val
  rw [lattice_apply,lattice_apply,sample,hh.adjoint,pull_real]
  rfl

variable [IsProbabilityMeasure ρ]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "J" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he
local notation "Θ" => Reality.plane hν hv (ht.mono_left hu)

theorem j_star (x : space Q) : (Θ).act (J x) = J ((recordStar Q).act x) := by
  apply (Light.Plane.realize hν hv (ht.mono_left hu)).injective
  change Reality.limitAct Reality.layer V (Light.Plane.realize hν hv (ht.mono_left hu) (J x)) = _
  rw [j_realize,j_realize,physical_apply,physical_apply,Reality.limit_vector]
  refine congrArg (Light.Ultra.vector V) (Subtype.ext (funext fun p => ?_))
  have hh : Reality.Real (Reality.whole ν) (Reality.layer p) (Light.Plane.restrict ν p) :=
    Reality.align_real (fun z => Reality.atom_real z) (fun z => Reality.sample_real p z)
  rw [Reality.rows_apply,Light.Plane.push_apply,Light.Plane.push_apply,hh,lattice_star]

theorem real_words (hQ : FirstZero.RegularLaw Q) : RealWords hQ (Θ) (J) := by
  intro m l u
  rw [j_star,recordStar_project]
  refine congrArg (fun x => J (project Q x)) (Lp.ext ?_)
  refine (Reality.square_ae _ _).trans ?_
  filter_upwards [sampleWord_ae hQ l u] with x hx
  rw [hx,Complex.conj_ofReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Path
