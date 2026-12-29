module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import UniqueCFT.Conformal.Domain.Triple
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real

/-! A chain on a positive ray has strong magnetic boundary values along the real axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter Set QFTInfra.WightmanAxiom
open Probe (Clock Letter Traces chain increments level_pos)
open Recovery.Plane (space vacuum)
open UniqueCFT.Diamond.Domain (UpperBound)
open scoped Topology

/-- The time of an insertion is the sum of the elapsed gaps, including its own gap. -/
def chainTime {k : ℕ} (s : ℝ) (d : Fin k → ℝ) (i : Fin k) : ℝ :=
  ∑ j ∈ Finset.Iic i, s * d j

private theorem chainTime_increments {k : ℕ} (s : ℝ) (d : Fin k → ℝ) (i : Fin k) :
    increments (chainTime s d) i = s * d i := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
    cases i using Fin.cases with
    | zero =>
      rw [Probe.increments_zero, chainTime,
        show Finset.Iic (0 : Fin (k + 1)) = {0} by
          ext j
          simp]
      exact Finset.sum_singleton _ _
    | succ i =>
      have h : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert]
        refine ⟨fun hj => (eq_or_lt_of_le hj).imp_right ?_, ?_⟩
        · intro hj
          exact Nat.le_of_lt_succ hj
        · rintro (rfl | hj)
          · exact le_rfl
          · exact hj.trans i.castSucc_lt_succ.le
      rw [Probe.increments_succ, chainTime, chainTime, h,
        Finset.sum_insert (by simpa only [Finset.mem_Iic] using not_le_of_gt i.castSucc_lt_succ),
        add_sub_cancel_right]

/-- Translate the centers of the letters to their cumulative real times. -/
def chainWord {k : ℕ} (b : Fin k → Letter) (d : Fin k → ℝ) (s : ℝ) : List Letter :=
  List.ofFn fun i => { b i with point := ((b i).point.1 + chainTime s d i, (b i).point.2) }

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Traces hm) {C : ℂ → space Q →L[ℂ] space Q} (H : Clock C (vacuum Q))

/-- Equal cutoff heights are used at every insertion, with the gaps on one complex ray. -/
def chainRay {k : ℕ} (b : Fin k → Letter) (d : Fin k → ℝ) (n : ℕ) (z : ℂ) : space Q :=
  chain C (vacuum Q) k (fun i => z * (d i : ℂ)) (fun i => T.pulse H (b i) (level_pos n))

theorem chainRay_upper {k : ℕ} (b : Fin k → Letter) (d : Fin k → ℝ)
    (hd : ∀ i, 0 < d i) (n : ℕ) :
    UpperBound (chainRay T H b d n) ((∑ i, ‖T.pulse H (b i) (level_pos n)‖) ^ k) := by
  let B (i : Fin k) := T.pulse H (b i) (level_pos n)
  let L (z : ℂ) (i : Fin k) := z * (d i : ℂ)
  have hL : Differentiable ℂ L := differentiable_pi.mpr fun i => differentiable_id.mul_const _
  have him (z : ℂ) (i : Fin k) : (L z i).im = z.im * d i := by
    simp [L, Complex.mul_im]
  have h₁ : MapsTo L {z : ℂ | 0 ≤ z.im} {a | ∀ i, 0 ≤ (a i).im} := by
    intro z hz i
    rw [him]
    exact mul_nonneg hz (hd i).le
  have h₂ : MapsTo L {z : ℂ | 0 < z.im} {a | ∀ i, 0 < (a i).im} := by
    intro z hz i
    rw [him]
    exact mul_pos hz (hd i)
  have hb (i : Fin k) : ‖B i‖ ≤ ∑ j, ‖B j‖ :=
    Finset.single_le_sum (fun j _ => norm_nonneg (B j)) (Finset.mem_univ i)
  exact ⟨(H.chain_differentiable k B).comp hL.differentiableOn h₂,
    (H.chain_continuous k B).comp hL.continuous.continuousOn h₁,
    fun z hz => H.chain_bound (Finset.sum_nonneg fun i _ => norm_nonneg (B i)) (L z) B (h₁ hz) hb⟩

theorem chainRay_product {k : ℕ} (b : Fin k → Letter) (d : Fin k → ℝ) (n : ℕ) (s : ℝ) :
    chainRay T H b d n s = T.product H n (chainWord b d s) (vacuum Q) := by
  let B (i : Fin k) := T.pulse H (b i) (level_pos n)
  let u := chainTime s d
  have he := Transfer.chain_real_translate H B u 0
  simp only [sub_zero, Complex.ofReal_zero, neg_zero, H.zero, one_apply_eq_self] at he
  simp only [u, chainTime_increments, Complex.ofReal_mul] at he
  change chain C (vacuum Q) k (fun i => (s : ℂ) * (d i : ℂ)) B = _
  rw [he, chainWord, Traces.product, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext i
  change C (u i : ℂ) * B i * C (-(u i : ℂ)) = T.pulse H (timeLetter (u i) (b i)) (level_pos n)
  apply ContinuousLinearMap.ext
  intro x
  change C (u i : ℂ) (B i (C (-(u i : ℂ)) x)) =
    T.pulse H (timeLetter (u i) (b i)) (level_pos n) x
  have hh := time_pulse T H (u i) (b i) (level_pos n) (C (-(u i : ℂ)) x)
  have hcancel : C (u i : ℂ) (C (-(u i : ℂ)) x) = x := by
    change (C (u i : ℂ) * C (-(u i : ℂ))) x = x
    rw [← H.add (by simp) (by simp), add_neg_cancel, H.zero, one_apply_eq_self]
  rw [hcancel] at hh
  exact hh.symm

theorem chainRay_real_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    {k : ℕ} (b : Fin k → Letter) (d : Fin k → ℝ) (s : ℝ) :
    ∃ x : E, Tendsto (fun n => chainRay T H b d n s) atTop (𝓝 (I x)) :=
  ⟨A.vector ((chainWord b d s).map Letter.entry),
    (hI (chainWord b d s)).congr fun n => (chainRay_product T H b d n s).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
