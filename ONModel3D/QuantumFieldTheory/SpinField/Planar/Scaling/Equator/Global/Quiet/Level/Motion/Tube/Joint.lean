module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Tube.Coordinate
public import UniqueCFT.Conformal.Modular.Bisognano.BoostPhase
import Mathlib.Tactic.Ring

/-! The phase of a whole rapidity chart packet. Each momentum is
recovered by differentiation in the same particle's three variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube

open Complex MeasureTheory Filter Set
open UniqueCFT.Modular.Bisognano (Flat partialAt Amplitude)
open scoped ContDiff Topology
open UniqueCFT.GNS (flatPoint)
open UniqueCFT.Modular.Bisognano.BoostBlock (coord linear_form)

variable {n : ℕ}

def angle (c z : ℂ) (p x : Flat (n * (2+1))) : ℂ :=
  ∑ i : Fin n, single c z (flatPoint p i) (flatPoint x i)

theorem angle_smooth (c : ℂ) :
    ContDiff ℝ ∞ (fun q : ℂ × Flat (n * (2+1)) × Flat (n * (2+1)) => angle c q.1 q.2.1 q.2.2) := by
  unfold angle
  refine ContDiff.sum fun i _ => ?_
  have hj : ContDiff ℝ ∞ (fun q : ℂ × Flat (n * (2+1)) × Flat (n * (2+1)) =>
      (q.1,flatPoint q.2.1 i,flatPoint q.2.2 i)) := by
    unfold flatPoint
    fun_prop
  exact (single_smooth c).comp hj

private theorem line (c z : ℂ) (p x v : Flat (n * (2+1))) :
    HasLineDerivAt ℝ (angle c z p)
      (∑ i : Fin n, slope c z (flatPoint p i) (flatPoint x i) (flatPoint v i)) x v := by
  unfold HasLineDerivAt angle
  refine HasDerivAt.fun_sum fun i _ => ?_
  simp only [flatPoint,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  exact single_derivative c z _ _ _

theorem angle_partial (c z : ℂ) (p x : Flat (n * (2+1))) (i : Fin n) (j : Fin 3) :
    partialAt (coord i j) (angle c z p) x =
      slope c z (flatPoint p i) (flatPoint x i) (Pi.single j 1) := by
  have hs := (angle_smooth (n := n) c).comp
    (show ContDiff ℝ ∞ (fun x : Flat (n * (2+1)) => (z,p,x)) by fun_prop)
  change ContDiff ℝ ∞ (angle c z p) at hs
  rw [partialAt,← (hs.differentiable (by simp) x).lineDeriv_eq_fderiv,(line c z p x _).lineDeriv,
    Finset.sum_eq_single i]
  · have he : flatPoint (Pi.single (coord i j) 1) i = Pi.single j 1 := by
      funext k
      simp [flatPoint,coord,Pi.single_apply]
    rw [he]
  · intro k _ hk
    have he : flatPoint (Pi.single (coord i j) 1) k = 0 := by
      funext l
      simp [flatPoint,coord,hk]
    rw [he]
    simp [slope]
  · simp

theorem angle_inverse {c : ℂ} (hc : c ≠ 0) (k : Fin (n * (2+1))) :
    ∃ B : Fin (n * (2+1)) → ℂ → Flat (n * (2+1)) → ℂ,
      (∀ j, ContDiff ℝ ∞ (B j).uncurry) ∧
      ∀ z p x, (p k : ℂ) = ∑ j, B j z x * partialAt j (angle c z p) x := by
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := 2+1)).surjective k
  let B (k : Fin (n * (2+1))) (z : ℂ) (x : Flat (n * (2+1))) :=
    if (finProdFinEquiv.symm k).1 = i then dual c j (finProdFinEquiv.symm k).2 z (flatPoint x i) else 0
  refine ⟨B,fun k => ?_,fun z p x => ?_⟩
  · change ContDiff ℝ ∞ (fun q : ℂ × Flat (n * (2+1)) => B k q.1 q.2)
    unfold B
    by_cases he : (finProdFinEquiv.symm k).1 = i
    · simp only [ite_eq_left he]
      exact (dual_smooth c j _).comp
        (show ContDiff ℝ ∞ (fun q : ℂ × Flat (n * (2+1)) => (q.1,flatPoint q.2 i)) by
          unfold flatPoint
          fun_prop)
    simp only [ite_eq_right he]
    exact contDiff_const
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp only [B,Equiv.symm_apply_apply,ite_true]
    refine (single_inverse hc z (flatPoint p i) (flatPoint x i) j).trans ?_
    exact Finset.sum_congr rfl fun l _ => congrArg _ (angle_partial c z p x i l).symm
  · intro k _ hk
    simp only [B,Equiv.symm_apply_apply,ite_eq_right hk,zero_mul,Finset.sum_const_zero]
  · simp

def chartPhase (n : ℕ) {c : ℂ} (hc : c ≠ 0) : Phase (n * (2+1)) where
  angle := angle c
  smooth := angle_smooth c
  entire p x := Differentiable.fun_sum fun _ _ => single_entire c _ _
  momentum := by
    intro z x
    apply linear_form
    · intro p q
      unfold angle
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [single,flatPoint,map_add,Pi.add_apply,ofReal_add]
      ring
    · intro r p
      unfold angle
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [single,flatPoint,map_smul,Pi.smul_apply,smul_eq_mul,ofReal_mul]
      ring
  inverse := angle_inverse hc

theorem angle_sum (c z : ℂ) (p x : Flat (n * (2+1))) :
    angle c z p x = c * ∑ i, ∑ j, (flatPoint p i j : ℂ) * point z (flatPoint x i) j := by
  simp only [angle,single_sum,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk.Tube
