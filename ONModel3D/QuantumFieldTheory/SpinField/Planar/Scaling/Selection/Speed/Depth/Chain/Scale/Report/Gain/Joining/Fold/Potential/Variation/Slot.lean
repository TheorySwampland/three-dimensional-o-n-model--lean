module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Weight
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A polarized energy slot is the conditional covariance divided by its insertion count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset PowerSeries UniqueCFT.Report
open Meet.Taylor (response partition series multiply series_coeff raw_zero partition_unit)
open scoped Classical

variable {Ω : Type} [Fintype Ω] (p : Law Ω) (D W G : Ω → ℝ)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Chain.Scale.Report.Gain.Carrier.Balance
variable {I : Type}

theorem response_scale (c : ℝ) :
    response p (c • D) G = rescale c (response p D G) := by
  ext n
  have h : Meet.Coefficient.row p n (fun _ => c • D) =
      c^n • Meet.Coefficient.row p n (fun _ => D) := by
    simpa using (Meet.Coefficient.row p n).map_smul_univ (fun _ => c) (fun _ => D)
  have hh := congrArg (fun L => L G) h
  simpa only [Meet.Coefficient.row_apply,_root_.smul_apply,smul_eq_mul,coeff_rescale] using hh

theorem connected_scale (c : ℝ) (n : ℕ) :
    coeff n (connected p (c • D) W G) = c ^ n * coeff n (connected p D W G) := by
  rw [← coeff_rescale,connected,connected,map_sub (rescale _),map_mul (rescale _),
    response_scale,response_scale,response_scale]

def conditional (u : Ω → I) (x : Ω) :=
  connected (slice p u x) (fun z => D z.val) (fun z => W z.val) (fun z => G z.val)

theorem slot_derivative (u : Ω → I) (x : Ω) (n : ℕ) :
    HasDerivAt (fun t : ℝ => singleSlot p u n D (t • W) G x)
      (((n:ℝ)+1)⁻¹ * coeff n (conditional p D W G u x)) 0 := by
  let b := coeff n (conditional p D W G u x)
  let F := fun (S : Finset ℕ) (t : ℝ) => (-1:ℝ)^S.card *
    (Fibre.response p u (n+1) ((S.card:ℝ) • D + t • W) G x -
      Fibre.response p u (n+1) ((S.card:ℝ) • D) G x)
  have h (S : Finset ℕ) : HasDerivAt (F S) ((-1:ℝ)^S.card * ((S.card:ℝ)^n * b)) 0 := by
    have hh := successor (slice p u x) ((S.card:ℝ) • (fun z => D z.val))
      (fun z => W z.val) (fun z => G z.val) n
    rw [connected_scale] at hh
    exact (hh.sub_const _).const_mul _
  have hs := (HasDerivAt.fun_sum (u := (range n).powerset) (fun S _ => h S)).const_mul
    ((-1:ℝ)^n / ((n+1).factorial:ℝ))
  have hd : ∑ S ∈ (range n).powerset, (-1:ℝ)^S.card * (S.card:ℝ)^n =
      (-1:ℝ)^n * n.factorial := by
    simpa only [zero_add,fwdDiff_iter_eq_factorial,Pi.natCast_apply] using
      difference_cards n (fun x => x ^ n) 0
  have ht : ((-1:ℝ)^n / ((n+1).factorial:ℝ)) *
      ∑ S ∈ (range n).powerset, (-1:ℝ)^S.card * ((S.card:ℝ)^n * b) =
        ((n:ℝ)+1)⁻¹ * b := by
    simp_rw [← mul_assoc ((-1:ℝ)^_)]
    rw [← sum_mul,hd,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [div_mul_eq_mul_div,← mul_assoc,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow]
    field_simp
  rw [ht] at hs
  simpa only [singleSlot_eq,polarSum_apply,Pi.sub_apply,F] using hs

theorem slot (u : Ω → I) (x : Ω) (n : ℕ) :
    singleSlot p u n D W G x =
      ((n:ℝ)+1)⁻¹ * coeff n (conditional p D W G u x) := by
  let L : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => singleSlot p u n D (t • W) G x)
    (fun s t => by rw [add_smul,singleSlot_add,Pi.add_apply])
  have hu : HasDerivAt L (((n:ℝ)+1)⁻¹ * coeff n (conditional p D W G u x)) 0 :=
    slot_derivative p D W G u x n
  have hc := continuous_of_continuousAt_zero L hu.continuousAt
  have he : ⇑L = fun t => t * L 1 := funext fun t => by
    simpa only [smul_eq_mul,mul_one] using map_real_smul L hc t 1
  have hd : HasDerivAt L (L 1) 0 := by
    rw [he]
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const (L 1)
  have hs := hd.unique hu
  change singleSlot p u n D ((1:ℝ) • W) G x = _ at hs
  rwa [one_smul] at hs

theorem swap (u : Ω → I) (n : ℕ) :
    singleSlot p u n D W G = singleSlot p u n D G W := by
  funext x
  rw [slot,slot,conditional,conditional,connected_swap]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
