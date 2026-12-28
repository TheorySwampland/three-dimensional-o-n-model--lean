module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Selection

/-! Recovery from a unit template and critical lattice tests. The
Ward measurement determines the dilation law on the chosen cluster.
Only scalar lattice readings of the two annular observations are
required, without an input radial resolution or thermal exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open ConformalFieldTheory
open scoped Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest}
    {hS : IsRawField S} {u : ℕ → ℕ}

/-- The normalization is fixed by the probe even in the annular
experiment. No relation between different cluster laws is imposed. -/
def Trial (h : Uniqueness.Realizes ν S p u Q) (hS : IsRawField S) : Prop :=
  Tests u h.pos 0 ∧ ∃ (T : Single.Template) (k : ℝ),
    Single.Reading h hS T (dimension p Q) k ∧
    Single.Integer (T.annulus (dimension p Q)) ν hS p Q ∧ Detects u h.pos k

theorem Trial.observation {h : Uniqueness.Realizes ν S p u Q} (ht : Trial h hS)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Lattice.Vanishes (fun i =>
      law ν S (probeUnit ν S p) (reciprocal (u i) (h.pos i))) p) :
    ∃ A k, Observation ν hS p Q u A (dimension p Q) k := by
  obtain ⟨he,T,k,hr,hg,hd⟩ := ht
  have hs := (Equator.Rigid.primary_of_measurement hν hS hp h.cluster h.limit hw).2.1
  obtain ⟨ha,hc⟩ := hr.shape hs
  exact ⟨_,k,h,ha,hc,hg,hw,he,hd⟩

theorem on_integers (hw : Equator.Rigid.Measured ν S p)
    (h : Uniqueness.Realizes ν S p u Q) :
    Lattice.Vanishes (fun i =>
      law ν S (probeUnit ν S p) (reciprocal (u i) (h.pos i))) p := by
  have ht : Tendsto (fun i => u i - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp h.strict.tendsto_atTop
  have he (i) : reciprocal (u i - 1 + 1) (Nat.succ_pos _) = reciprocal (u i) (h.pos i) := by
    apply Subtype.ext
    simp only [reciprocal,Nat.sub_add_cancel (h.pos i)]
  simpa only [Function.comp_def,he] using Equator.Rigid.measurement_subseq hw ht

theorem observed (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p)
    (ht : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Uniqueness.Realizes ν S p u Q, Trial h hS) :
    Observed ν hS p := by
  intro Q hQ
  obtain ⟨u,h,ht'⟩ := ht Q hQ
  obtain ⟨A,k,ha⟩ := ht'.observation hν hp (on_integers hw h)
  exact ⟨u,A,dimension p Q,k,ha⟩

theorem recovers (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p) (hc : Current.BoundedTwist)
    (ht : ∀ (u : ℕ → ℕ) (Q : FieldLaw 2) (h : Uniqueness.Realizes ν S p u Q), Trial h hS) :
    Recovers ν hS p := by
  refine Observed.recovers (observed hν hp hw ?_) hν hp hc
  intro Q hQ
  obtain ⟨u,h⟩ := (Uniqueness.realizes_iff hν hS hp).mp hQ
  exact ⟨u,h,ht u Q h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary
end
