module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Target
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Torus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Wick
import Mathlib.Tactic

/-! The finite path measure of the root and the weight of a hit, plateau/hit.md (1).
The mark with all coefficients one is the squared length of the root spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open scoped ENNReal
open Selector.Circle (path mark marks mom Field)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

theorem path_finite (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (y z : I) :
    IsFiniteMeasure (path u v hJ i j y z) := by
  rw [Circle.path_eq]
  have hf (a : I) : 0 ≤ (Pi.single a 1 : I → ℝ) := by
    intro x
    simp only [Pi.single_apply, Pi.zero_apply]
    split_ifs <;> norm_num
  have := Graph.Bridge.Result.finite (u := u) (v := v) hij hJ
    (fun _ : Fin 1 => hf y) fun _ => hf z
  infer_instance

omit [DecidableEq I] in
theorem mom_trace (u v : E → I) (J : E → ℝ) (y : I) :
    mom u v J (mark (fun _ : Fin N => 1) y) 1 = 1 := by
  refine Eq.trans ?_ (Circle.mom_unit (N := N) u v J 1)
  rw [Circle.mom_one, Circle.mom_one]
  refine congrArg _ (funext fun σ => ?_)
  simp only [mark, map_sum, map_pow, MvPolynomial.eval_X, map_one, one_mul]
  norm_cast
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

/-- Cutting a circle at a root gives total bridge mass `2 / N`. -/
theorem path_mass (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (y : I) :
    (path u v hJ i j y y).real univ = 2 / (N.val : ℝ) := by
  have h := Circle.circle (u := u) (v := v) hij hJ (fun _ => 1) (fun _ : Unit => fun _ => 1)
    (fun _ => y) ∅ y
  simp only [marks, Finset.prod_empty, mul_one, mom_trace, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul,
    Finset.sdiff_empty, Circle.mom_unit, integral_const, Complex.real_smul] at h
  have hn : (N.val : ℝ) ≠ 0 := by exact_mod_cast N.pos.ne'
  rw [eq_div_iff hn]
  have h' := congrArg Complex.re h
  simp at h'
  linarith

/-- The upper estimate from the mass of paths avoiding the observed spins. -/
theorem weight_le (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (x : Site) (S : Finset Site)
    (k : ℕ) (hx : dyadicProjection k x ∉ S.image (dyadicProjection k)) :
    weight h i j x S k ≤ 2 / (N.val : ℝ) - 2 * Stiffness.Predict.avoidKernel (N := N)
      (Far.Domination.link β (dyadicProjection k)) 0 (S.image (dyadicProjection k))
        (dyadicProjection k x) (dyadicProjection k x) := by
  let p := dyadicProjection k
  let P := path Prod.fst (torusTarget p) (Circle.strength h k) i j (p x) (p x)
  let A : Set (DyadicTorus k → ℝ) := {T | ∀ s ∈ S.image p, T s = 0}
  have hA : MeasurableSet A := by
    simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply s) measurable_const
  have he : weight h i j x S k = P.real Aᶜ := by
    refine congrArg P.real ?_
    ext T
    simp [A, p]
  have : IsFiniteMeasure P := path_finite hij _ _ _
  have ht : P.real univ = 2 / (N.val : ℝ) := path_mass hij _ _
  have ha := avoid_le_path (u := Prod.fst) (v := torusTarget p) hij (Circle.strength h k)
    (S.image p) hx (p x)
  have ha' : 2 * Stiffness.Predict.avoidKernel (N := N) (Far.Domination.link β p) 0
      (S.image p) (p x) (p x) ≤ P.real A := by
    rw [link_couple]
    exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
      (ha.trans_eq (ENNReal.ofReal_toReal (measure_ne_top P A)).symm)
  rw [he, ← ht, ← measureReal_add_measureReal_compl hA]
  exact le_sub_iff_add_le.mpr ((add_le_add_right ha' _).trans_eq (add_comm _ _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
