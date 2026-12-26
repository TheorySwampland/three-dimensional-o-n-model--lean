module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Separate.Cross
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Separation
import Mathlib.Tactic.Abel

/-! Remove one positive leg on the ferromagnetic double graph.
A partner is an occurrence in the negative list, so marks at the
same physical site still contribute separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels labels_cons legSum_congr legSum_mul)
open XY (evaluation)

variable {I E : Type} [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E)
    {v : I → ℝ} {P N P' N' : List (Bool × I)}

theorem physical_perm (hv : 0 ≤ v) (hp : P.Perm P') (hn : N.Perm N') :
    physical g v P N = physical g v P' N' := by
  have he : labels P = labels P' := (hp.map evaluation).prod_eq
  have hf : labels N = labels N' := (hn.map evaluation).prod_eq
  rw [physical_fourier g v hv, physical_fourier g v hv, he, hf]

theorem physical_comm (hv : 0 ≤ v) (P N : List (Bool × I)) :
    physical g v P N = physical g v N P := by
  classical
  rw [physical_residual g v hv, physical_residual g v hv, Sector.residual_comm]

private theorem total_count {X : Type} [Fintype X] [DecidableEq X] (p : List X) :
    Group.total (fun i => p.count i) = p.length := by
  simpa only [Group.total,Multiset.coe_count,Multiset.coe_card] using
    (Multiset.sum_count_eq_card (m := (p : Multiset X)) (fun i _ => Finset.mem_univ i))

theorem physical_unbalanced (hv : 0 ≤ v) (h : P.length ≠ N.length) :
    physical g v P N = 0 := by
  classical
  rw [physical_residual g v hv, Group.residual_unbalanced _ (by rwa [total_count,total_count]),
    mul_zero]

theorem remove (hv : 0 ≤ v) (i : Bool × I) (P N : List (Bool × I)) :
    physical g v (i::P) N ≤ Removal.mark (fun j m =>
      response (double g v hv) 1 i j * physical g v P m) N := by
  classical
  let G := double g v hv
  have h := Arm.fourier_leg G G.nonneg (labels (i::P) / labels N) 1 i P N (div_one _)
  rw [XY.fourier_one,mul_one] at h
  rw [physical_fourier g v hv,Removal.mark_erase
    (fun j m => response (double g v hv) 1 i j * physical g v P m) (fun j m k he =>
    congrArg (response (double g v hv) 1 i j * ·) (physical_perm g hv (List.Perm.refl P) he))]
  refine (mul_le_mul_of_nonneg_left h (mass_pos g v).le).trans_eq ?_
  rw [← legSum_mul]
  apply legSum_congr
  intro j hj
  have he : labels N = evaluation j * labels (N.erase j) :=
    (List.prod_map_erase evaluation hj).symm
  have hd : labels (i::P) / labels N * evaluation j / evaluation i = labels P / labels (N.erase j) := by
    rw [labels_cons,he]
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul]
    abel
  rw [hd,one_mul,physical_fourier g v hv]
  simp only [response,Pi.one_apply,Real.sqrt_one,one_mul,Graph.weaken_one,G]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
