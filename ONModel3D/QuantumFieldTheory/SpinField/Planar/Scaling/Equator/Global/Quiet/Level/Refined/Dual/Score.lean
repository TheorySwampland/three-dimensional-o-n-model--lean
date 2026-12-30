module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Limit
public import UniqueCFT.Entropy.Pressure.Approximation.Continuity
public import UniqueCFT.Entropy.WordEntry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Gain
import Mathlib.Tactic.Linarith

/-! Upper approximation of the score by approximating the commutant
from within. A reciprocal test can be transferred along any sequence
recovering its two vector evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Filter MeasureTheory Real Set
open UniqueCFT.Entropy.Kosaki (integrand envelope integrableOn_envelope integrand_le_envelope)
open scoped Topology

variable {A t : ℝ}

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Pressure.Approximation
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {x Ω : H}
    {S : ℕ → VonNeumannAlgebra H}

open Corner.Linear (Recovers cost FiniteAt)
local notation "V" => UniqueCFT.Entropy.Pressure.Approximation.value

open Amplification (put Space diag diag_put put_apply inner_put_left)

private def block (B : Space Unit H →L[ℂ] H) := B.comp (put ())

private theorem block_mem (B : DualTest M) : block B.val ∈ M.commutant := by
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun X hX => ?_
  apply ContinuousLinearMap.ext
  intro u
  have h := B.property X hX (put () u)
  rw [diag_put] at h
  exact h.symm

private theorem block_star (B : Space Unit H →L[ℂ] H) (x : H) :
    star (block B) x = B.adjoint x () := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    ← inner_put_left,ContinuousLinearMap.adjoint_inner_right]
  rfl

private theorem block_eq (B : DualTest M) (x Ω : H) (t : ℝ) :
    reciprocal M Ω x t B =
      2 * (⟪x,block B.val Ω⟫_ℂ).re - (t⁻¹ * ‖block B.val Ω‖^2 + ‖star (block B.val) x‖^2) := by
  have he : source Ω = put () Ω := by
    refine PiLp.ext fun i => ?_
    rw [put_apply,ite_eq_left (Subsingleton.elim _ _)]
    rfl
  rw [reciprocal,he,block_star,PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
  rfl

private theorem reciprocal_bound_of_mem {B : H →L[ℂ] H}
    (hb : B ∈ M.commutant) (x Ω : H) (ht : 0 < t) :
    2 * (⟪x,B Ω⟫_ℂ).re - (t⁻¹ * ‖B Ω‖^2 + ‖star B x‖^2) ≤ complement M Ω x t := by
  let T := B.comp (PiLp.proj 2 (fun _ : Unit => H) ())
  have hT : T ∈ Purification.intertwiners Unit M := by
    intro X hX z
    exact (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hb X hX) (z ())).symm
  have he : block T = B := by
    apply ContinuousLinearMap.ext
    intro z
    change B (put () z ()) = B z
    rw [put_apply,ite_eq_left rfl]
  have hv := reciprocal_le M Ω x ht ⟨T,hT⟩
  rwa [block_eq,show block (⟨T,hT⟩ : DualTest M).val = B from he] at hv

theorem score_from_above (hl : ∀ n, M ≤ S n)
    (h : Recovers (fun n => (S n).commutant) M.commutant Ω x) (ht : 0 < t) :
    Tendsto (fun n => V (S n) Ω x t) atTop (𝓝 (V M Ω x t)) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le (Level.Relative.score_mono (hl n) x Ω ht),fun b hb => ?_⟩
  have hm : t * (‖x‖^2 - t*b) < complement M Ω x t := by
    rw [← balance_scaled M Ω x ht]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left (mul_lt_mul_of_pos_left hb ht) _) ht
  unfold complement at hm
  obtain ⟨B,hB⟩ := exists_lt_of_lt_ciSup hm
  rw [block_eq] at hB
  obtain ⟨a,ha,hx,hy⟩ := h.test _ (block_mem B)
  have hv : Tendsto (fun n => 2 * (⟪x,a n Ω⟫_ℂ).re - (t⁻¹ * ‖a n Ω‖^2 + ‖star (a n) x‖^2))
      atTop (𝓝 (2 * (⟪x,block B.val Ω⟫_ℂ).re -
        (t⁻¹ * ‖block B.val Ω‖^2 + ‖star (block B.val) x‖^2))) :=
    (((Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner hx)).const_mul 2).sub
      (((hx.norm.pow 2).const_mul _).add (hy.norm.pow 2))
  filter_upwards [hv.eventually_const_lt hB] with n hn
  have he := hn.trans_le (reciprocal_bound_of_mem (ha n) x Ω ht)
  rw [← balance_scaled (S n) Ω x ht] at he
  exact lt_of_mul_lt_mul_left (by
    have ha := lt_of_mul_lt_mul_left he ht.le
    linarith only [ha]) ht.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
