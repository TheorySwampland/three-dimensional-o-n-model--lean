module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Hole.Finite
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Enlarge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-!
# A finite graph with one auxiliary angle

The second field is a collection of bonds to a single extra vertex,
while the first field is fixed. All original bonds are defined on an
ambient set. Setting a coupling to zero removes the bond without changing
the ambient spin product.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B D Ω : Finset Site}
    {s r : ℕ} {x y : Site} {C t : ℝ}

open LayerBridge.Twist (liftCharge liftCharge_apply)

abbrev Vertex (Ω : Finset Site) := ↥Ω ⊕ Unit
abbrev Edge (Ω B A : Finset Site) := ↥(incidentBonds Ω) ⊕ (↥B ⊕ ↥A)

def auxiliary (Ω : Finset Site) : XY.Charge (Vertex Ω) := XY.evaluation (Sum.inr ())

def charges (Ω B A : Finset Site) : Edge Ω B A → XY.Charge (Vertex Ω) :=
  Sum.elim (fun e => liftCharge Unit (XY.bondCharge Ω e))
    (Sum.elim (fun i => liftCharge Unit (XY.inside Ω i.val))
      (fun j => liftCharge Unit (XY.inside Ω j.val) / auxiliary Ω))

def coupling (t : ℝ) (Ω D B A : Finset Site) : Edge Ω B A → ℝ :=
  Sum.elim (XY.freeCoupling betaChi D Ω) (fun _ => t)

def graph (t : ℝ) (Ω D B A : Finset Site) :=
  XY.angleWeight (charges Ω B A) (coupling t Ω D B A) 1

private theorem source_sum (h : D ⊆ Ω) (hB : B ⊆ D) (u : Circle) (η : Pattern 2 Ω) :
    (∑ i : ↥B, t * XY.re (XY.inside Ω i.val (XY.points ↥Ω η) / u)) =
      t * source B u (fillRegion D XY.aligned (Finset.restrict₂ (π := fun _ => Spin 2) h η)) := by
  rw [source, ← Finset.sum_attach B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [XY.inside, dite_eq_left (h (hB i.property)), fillRegion, dite_eq_left (hB i.property)]
  rfl

theorem graph_eq (h : D ⊆ Ω) (hB : B ⊆ D) (hA : A ⊆ D) (t : ℝ)
    (u : Unit → Circle) (η : Pattern 2 Ω) :
    let ξ := Finset.restrict₂ (π := fun _ => Spin 2) h η
    graph t Ω D B A (Sum.elim (XY.points ↥Ω η) u) =
      ONModel3D.weight betaChi D 0 ξ *
        (soft t B 1 (fillRegion D XY.aligned ξ) * soft t A (u ()) (fillRegion D XY.aligned ξ)) := by
  intro ξ
  rw [graph, XY.angleWeight, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Real.exp_add, Real.exp_add, XY.free_weight betaChi h η]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
  · rfl
  · have he := source_sum (t := t) h hB 1 η
    simp only [div_one] at he
    refine congrArg Real.exp ?_
    simp only [charges, coupling, Sum.elim_inr, Sum.elim_inl, Pi.one_apply, mul_one,
      liftCharge_apply]
    exact he
  · refine congrArg Real.exp ?_
    simp only [charges, coupling, Sum.elim_inr, Pi.one_apply, mul_one]
    exact source_sum h hA (u ()) η

theorem integral_graph (h : D ⊆ Ω) (hB : B ⊆ D) (hA : A ⊆ D)
    (t : ℝ) (u : Unit → Circle) :
    (∫ z, graph t Ω D B A (Sum.elim z u) ∂XY.product ↥Ω) = joint t D B A (u ()) := by
  let F (η : Pattern 2 D) := ONModel3D.weight betaChi D 0 η *
    (soft t B 1 (fillRegion D XY.aligned η) * soft t A (u ()) (fillRegion D XY.aligned η))
  have hf : Continuous F := (continuous_weight betaChi D 0).mul
    (((soft_continuous t B 1).comp (continuous_fill D XY.aligned)).mul
      ((soft_continuous t A (u ())).comp (continuous_fill D XY.aligned)))
  rw [← (XY.points_preserving ↥Ω).integral_comp (XY.points ↥Ω).measurableEmbedding]
  simp only [graph_eq h hB hA]
  exact XY.integral_restrict_reference h hf

theorem integral_auxiliary (h : D ⊆ Ω) (hB : B ⊆ D) (hA : A ⊆ D) (t : ℝ)
    {f : Circle → ℝ} (hf : Continuous f) :
    (∫ z, f (z (Sum.inr ())) * graph t Ω D B A z ∂XY.product (Vertex Ω)) =
      ∫ u, f u * joint t D B A u ∂XY.uniform := by
  have hc : Continuous (graph t Ω D B A) := XY.continuous_angleWeight _ _ _
  have hp := measurePreserving_eval (fun _ : Unit => XY.uniform) ()
  have he := integral_map hp.aemeasurable (hf.mul (joint_continuous t D B A)).aestronglyMeasurable
  rw [hp.map_eq] at he
  have hh : Continuous (fun z : Vertex Ω → Circle => f (z (Sum.inr ()))) :=
    hf.comp (continuous_apply (A := fun _ : Vertex Ω => Circle) (Sum.inr ()))
  rw [LayerBridge.Twist.integral_sum
    (fun z => f (z (Sum.inr ())) * graph t Ω D B A z) (hh.mul hc)]
  simp only [Sum.elim_inr, integral_const_mul, integral_graph h hB hA]
  exact he.symm

theorem ghost_graph (h : D ⊆ Ω) (hB : B ⊆ D) (hA : A ⊆ D) (t : ℝ) :
    ghost (XY.freeLaw betaChi D) t B A =
      XY.angleAverage (charges Ω B A) (coupling t Ω D B A) 1
        (XY.realTest (auxiliary Ω) 1) := by
  have hz := integral_auxiliary h hB hA t (f := fun _ => 1) continuous_const
  simp only [one_mul] at hz
  rw [ghost_eq, ← integral_auxiliary h hB hA t XY.continuous_re, ← hz]
  have he (z : Vertex Ω → Circle) : XY.realTest (auxiliary Ω) 1 z = XY.re (z (Sum.inr ())) := by
    change XY.re (z (Sum.inr ()) * 1) = _
    rw [mul_one]
  simp only [XY.angleAverage, he]
  rfl

theorem ghost_mono (ht : 0 ≤ t) (h : D ⊆ Ω) (hB : B ⊆ D) (hA : A ⊆ D) :
    ghost (XY.freeLaw betaChi D) t B A ≤ ghost (XY.freeLaw betaChi Ω) t B A := by
  rw [ghost_graph h hB hA, ghost_graph (Finset.Subset.refl Ω) (hB.trans h) (hA.trans h)]
  apply XY.comparison
  · rintro (e|i)
    · exact XY.freeCoupling_nonneg NonGaussian.Threshold.betaChi_pos.le D Ω e
    · exact ht
  · rintro (e|i)
    · exact XY.freeCoupling_le NonGaussian.Threshold.betaChi_pos.le le_rfl h e
    · exact le_rfl

theorem ghost_le (hν : IsFreeBoundaryState betaChi ν) (ht : 0 ≤ t)
    (hB : B ⊆ D) (hA : A ⊆ D) :
    ghost (XY.freeLaw betaChi D) t B A ≤ ghost ν t B A :=
  ge_of_tendsto (tendsto_ghost hν t B A)
    ((eventually_subset_box D).mono fun _ h => ghost_mono ht h hB hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Hole
end
