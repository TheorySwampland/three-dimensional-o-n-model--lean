module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Mixed
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Magnetic vectors are specified by the pairings of the time-zero
record with a finite word of plane traces. Distinct positive times already
give a total set of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Probe (Letter Traces)
open Planar.Recovery.Plane (space vacuum project vacuum_ae)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {n : ℕ} {T : Traces hm} {L : Fin n → Letter} {s : Fin n → ℝ} {u v : space Q}

/-- Projection of a word to the time-zero magnetic space. -/
def Reads (T : Traces hm) {n : ℕ} (L : Fin n → Letter) (s : Fin n → ℝ) (u : space Q) : Prop :=
  ∀ w : space Q, ⟪w,u⟫_ℂ = ∫ ω, star (w.val ω) * ((∏ i,
    T.read (L i).color (L i).level (L i).point.2 (move (Pi.single 0 (s i)) ω) : ℝ) : ℂ) ∂Q.toMeasure

theorem Reads.unique (hu : Reads T L s u) (hv : Reads T L s v) : u = v :=
  ext_inner_left ℂ fun w => (hu w).trans (hv w).symm

theorem reads_vacuum (T : Traces hm) (L : Fin 0 → Letter) (s : Fin 0 → ℝ) : Reads T L s (vacuum Q) := by
  intro w
  change ⟪w.val,(vacuum Q).val⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [vacuum_ae Q] with ω hω
  simp only [RCLike.inner_apply,hω,Fin.prod_univ_zero,Complex.ofReal_one,starRingEnd_apply,mul_one,one_mul]

/-- A trace word with a positive gap at the plane and between all its times. -/
def Positive (T : Traces hm) (u : space Q) : Prop :=
  ∃ (n : ℕ) (L : Fin n → Letter) (s : Fin n → ℝ), (∀ i, 0 < s i) ∧ Function.Injective s ∧ Reads T L s u

theorem positive_vacuum (T : Traces hm) : Positive T (vacuum Q) :=
  ⟨0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,reads_vacuum T _ _⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)
include hν hS hp hQ

theorem reads_exists (T : Traces hm) (L : Fin n → Letter) (s : Fin n → ℝ) :
    ∃ u, Reads T L s u := by
  obtain ⟨a,ha,hl⟩ := hQ
  have hprod := Complex.ofRealCLM.comp_memLp'
    (Axis.MagneticNet.product_memLp hν hS ha hl hp ⟨a,ha,hl⟩ hm T L s)
  let z := hprod.toLp _
  refine ⟨project Q z,fun w => ?_⟩
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hprod.coeFn_toLp] with ω hω
  rw [RCLike.inner_apply,show z ω = _ from hω,mul_comm]
  rfl

theorem positive_total (T : Traces hm) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)) :
    (Submodule.span ℂ {u | Positive T u}).topologicalClosure = ⊤ := by
  obtain ⟨a,ha,hl⟩ := hQ
  have hq : Q ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun u hu => ?_
  rw [Submodule.mem_bot]
  refine Axis.MagneticNet.trace_total hν hS ha hl hp hq T u (fun n L s hs hi => ?_) hn
  obtain ⟨v,hv⟩ := reads_exists hν hS hp hq T L s
  rw [← hv u]
  exact (Submodule.mem_orthogonal' _ _).mp hu v
    ((Submodule.le_topologicalClosure _)
      (Submodule.subset_span (show v ∈ {u | Positive T u} from ⟨n,L,s,hs,hi,hv⟩)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic
