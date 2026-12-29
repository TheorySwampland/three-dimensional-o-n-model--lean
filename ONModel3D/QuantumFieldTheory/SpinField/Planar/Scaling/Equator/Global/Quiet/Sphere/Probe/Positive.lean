module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Positive field inequalities on a single normalized cluster. First
grow the free volume at each exact spacing, then pass both longitudinal
and transverse observables on the realizing sequence of that cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open Collision (State UnitFn Window)
open scoped Topology

variable {Q : FieldLaw 2} {a b f : RealTest}

theorem zero_window : Window 0 := ⟨HasCompactSupport.zero,fun _ => le_rfl⟩

theorem sum_window (ha : Window a) (hb : Window b) : Window (a+b) :=
  ⟨ha.1.add hb.1,fun x => add_nonneg (ha.2 x) (hb.2 x)⟩

private theorem pass {ι : Type} {l : Filter ι} [l.NeBot]
    {x y z w : ι → ℝ} {u v r s : ℝ}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v))
    (hz : Tendsto z l (𝓝 r)) (hw : Tendsto w l (𝓝 s))
    (he : ∀ i, 0 ≤ x i-y i ∧ x i-y i ≤ z i ∧ z i ≤ w i) :
    0 ≤ u-v ∧ u-v ≤ r ∧ r ≤ s :=
  ⟨ge_of_tendsto (hx.sub hy) (.of_forall fun i => (he i).1),
    le_of_tendsto_of_tendsto' (hx.sub hy) hz (fun i => (he i).2.1),
    le_of_tendsto_of_tendsto' hz hw (fun i => (he i).2.2)⟩

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS

theorem lattice_response (z : UnitFn) (d : Spacing) (ha : Window a) (hb : Window b)
    (hf : Window f) :
    let M := law ν S z d
    0 ≤ mean M (a+b) f - mean M a f ∧
    mean M (a+b) f - mean M a f ≤ transverse M (a+b) f b ∧
    transverse M (a+b) f b ≤ transverse M 0 f b := by
  refine pass (Box.axial_limit hν hS z d (sum_window ha hb) hf)
    (Box.axial_limit hν hS z d ha hf) (Box.pair_limit hν hS z d (sum_window ha hb) hf hb)
    (Box.pair_limit hν hS z d zero_window hf hb) fun Λ => ?_
  have he : Box.weights z d Λ 0 = 0 := by funext i; simp [Box.weights]
  rw [Box.weights_add,he]
  exact Box.response (Box.weights_nonneg z d Λ ha) (Box.weights_nonneg z d Λ hb)
    (Box.weights_nonneg z d Λ hf)

theorem lattice_ward (z : UnitFn) (d : Spacing) (ha : Window a) (hf : Window f) :
    mean (law ν S z d) a f = transverse (law ν S z d) a f a :=
  tendsto_nhds_unique_of_eventuallyEq (Box.axial_limit hν hS z d ha hf)
    (Box.pair_limit hν hS z d ha hf ha) (.of_forall fun _ => Box.ward _ _)

variable (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
include hp hQ

theorem realizing :
    ∃ (z : UnitFn) (d : ℕ → Spacing), Vanishing d ∧
    HasFieldLimit atTop (fun n => law ν S z (d n)) (Rigid.normalizedLaw Q) := by
  obtain ⟨_,hg⟩ := Rigid.Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp hQ
  obtain ⟨d,hd,hl⟩ := hQ
  exact ⟨_,d,hd,Rigid.normalized_limit hν hS hp hd hl hu⟩

theorem cluster_response (ha : Window a) (hb : Window b) (hf : Window f) :
    let M := Rigid.normalizedLaw Q
    0 ≤ mean M (a+b) f - mean M a f ∧
    mean M (a+b) f - mean M a f ≤ transverse M (a+b) f b ∧
    transverse M (a+b) f b ≤ transverse M 0 f b := by
  obtain ⟨z,d,_,hl⟩ := realizing hν hS hp hQ
  have hr := fun n => FirstZero.law_regular hν hS z (d n)
  exact pass (mean_mesh hl hr (sum_window ha hb) hf) (mean_mesh hl hr ha hf)
    (transverse_mesh hl hr (sum_window ha hb) hf hb) (transverse_mesh hl hr zero_window hf hb)
    (fun n => lattice_response hν hS z (d n) ha hb hf)

theorem cluster_ward (ha : Window a) (hf : Window f) :
    mean (Rigid.normalizedLaw Q) a f = transverse (Rigid.normalizedLaw Q) a f a := by
  obtain ⟨z,d,_,hl⟩ := realizing hν hS hp hQ
  have hr := fun n => FirstZero.law_regular hν hS z (d n)
  exact tendsto_nhds_unique_of_eventuallyEq (mean_mesh hl hr ha hf)
    (transverse_mesh hl hr ha hf ha) (.of_forall fun n => lattice_ward hν hS z (d n) ha hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
