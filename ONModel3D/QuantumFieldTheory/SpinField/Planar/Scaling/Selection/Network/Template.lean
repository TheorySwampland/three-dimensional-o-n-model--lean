module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Configuration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Extend

/-! A radial reading on a nonempty open annulus determines the reading of
every interior magnetic word. The argument continues the diagonal Gram kernel
on the space of separated configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Stress Stress.Geometry Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalized_analytic)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {Δ a b : ℝ}

private theorem gram_analytic (s : Letter.Packet.Field.Radial.System Q Δ)
    (hk : FirstZero.Ball.Analytic (normalizedKernel Q)) {n : ℕ} (l : Fin n → Fin 2)
    {p : Config 2 n} (hp : Good p) :
    AnalyticAt ℝ (fun y : Config 2 n × Config 2 n =>
      ⟪state (magneticExtension (normalizedKernel Q)) Δ l y.1,
        state (magneticExtension (normalizedKernel Q)) Δ l y.2⟫_ℝ) (p, p) := by
  have hfst (i : Fin n) : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n => y.1 i) (p, p) :=
    ((ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.fst ℝ _ _)).analyticAt (p, p)
  have hsnd (i : Fin n) : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n => y.2 i) (p, p) :=
    ((ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt (p, p)
  have hw : AnalyticAt ℝ (fun y : Config 2 n × Config 2 n =>
      ∏ i, radius (inversion (y.1 i)) ^ (2 * Δ)) (p, p) :=
    Finset.analyticAt_fun_prod _ fun i _ =>
      (Current.Lattice.Identify.power_analytic (hp.2.1 i) Δ).comp
        (f := fun y : Config 2 n × Config 2 n => y.1 i) (x := (p, p)) (hfst i)
  let j (y : Config 2 n × Config 2 n) : Config 2 (n+n) := Fin.append (inversion ∘ y.1) y.2
  have hj : AnalyticAt ℝ j (p, p) := by
    refine AnalyticAt.pi (Fin.addCases (fun i => ?_) (fun i => ?_))
    · simpa only [j, Fin.append_left, Function.comp_def] using
        (Current.Lattice.Identify.inversion_analytic (hp.2.1 i)).comp
          (f := fun y : Config 2 n × Config 2 n => y.1 i) (x := (p, p)) (hfst i)
    · simpa only [j, Fin.append_right] using hsnd i
  have hK := (hk (n+n) (Fin.append l l) (j (p,p))
    ((hp.word l).joint_distinct (hp.word l))).comp (f := j) (x := (p,p)) hj
  refine (hw.mul hK).congr ?_
  filter_upwards [((good_open n).prod (good_open n)).mem_nhds
    (show (p, p) ∈ {x | Good x} ×ˢ {x | Good x} from ⟨hp, hp⟩)] with y hy
  rw [inner_state s.geometry.conformal l hy.1 l hy.2, pairing, spin, magneticExtension_spin,
    ← Word.scale_outer]
  rfl

/-- Open annular point states span a dense real subspace at a law whose
separated magnetic kernel is analytic. -/
theorem dense (s : Letter.Packet.Field.Radial.System Q Δ)
    (hk : FirstZero.Ball.Analytic (normalizedKernel Q)) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Dense ((Submodule.span ℝ (annulus Q Δ a b)) : Set (space Q Δ)) := by
  let G := magneticExtension (normalizedKernel Q)
  let M := (Submodule.span ℝ (annulus Q Δ a b)).topologicalClosure
  have hM : IsClosed (M : Set (space Q Δ)) := Submodule.isClosed_topologicalClosure _
  have hword (w : Word) : vector G Δ w ∈ M := by
    let v := state G Δ w.label
    obtain ⟨p, hp, hn⟩ := eventually_annulus ha.le hab hb w.length
    rw [vector_eq_state]
    refine Current.Lattice.Identify.mem_of_analytic_diagonal (good_preconnected w.length)
      v (fun q hq => gram_analytic s hk w.label hq) M hM ⟨p, hp, ?_⟩ w.point w.good
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [hn] with y hy
    change v y ∈ M
    rw [show v y = vector G Δ (hy.1.word w.label) by simp [v, state, hy.1]]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, hy.2, rfl⟩)
  intro x
  change x ∈ (M : Set (space Q Δ))
  refine (dense_lift G Δ).induction_on (p := fun u => u ∈ (M : Set (space Q Δ)))
    x hM fun f => ?_
  rw [← lin_vector, lin_combine]
  exact M.sum_mem fun w _ => M.smul_mem _ (hword w.val)

/-- At a true magnetic cluster the separated kernel analyticity used by
the annular continuation already follows from reconstruction. -/
theorem dense_of_cluster {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Letter.Packet.Field.Radial.System Q Δ)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    Dense ((Submodule.span ℝ (annulus Q Δ a b)) : Set (space Q Δ)) :=
  dense s (normalized_analytic hν hS hp hQ) ha hab hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template
end
