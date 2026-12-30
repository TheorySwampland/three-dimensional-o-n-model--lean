module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Matrix.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Event.Project
import Mathlib.Tactic.Linarith

/-! Register a finite measurement on one partner. Only after this
measurement may the output be enlarged to the entire tested factor. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification
open Read.Mix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A P Q R : VonNeumannAlgebra H} {d : ℕ} [NeZero d]
    {u : unitary (Space (Fin d) H →L[ℂ] Space (Fin d) H)}
    {ι : Type*} [Fintype ι] {Y : ι → H →L[ℂ] H}

theorem diag_total (β : Type*) [Fintype β] (h : ∑ i, star (Y i) * Y i = 1) :
    ∑ i, star (diag β (Y i)) * diag β (Y i) = 1 := by
  simp only [← diag_star,← diag_mul]
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply,one_apply_eq_self]
  apply PiLp.ext
  intro j
  change PiLp.proj 2 (𝕜 := ℂ) (fun _ : β => H) j
    (∑ i, diag β (star (Y i) * Y i) x) = x j
  rw [map_sum]
  change (∑ i, (star (Y i) * Y i) (x j)) = x j
  rw [← sum_apply,h,one_apply_eq_self]

theorem output_weighted (hu : u.val ∈ ampli (Fin d) A)
    (ha : Factor A) (hpq : P ≤ Q) (hq : Apart Q A) (x : H) :
    gain (ancilla (Fin d) H) (Amplification.lift (Fin d) P) (Amplification.lift (Fin d) Q)
      (motion u (put 0 x)) ≤ gain A P Q x := by
  by_cases hx : x = 0
  · rw [hx,map_zero,map_zero,gain_zero,gain_zero]
  have he : (‖x‖ : ℂ) • direction x = x :=
    smul_inv_smul₀ (by exact_mod_cast (norm_ne_zero_iff.mpr hx)) _
  have hn := norm_direction hx
  have hm : ‖motion u (put 0 (direction x))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,put_norm,hn]
  rw [← he,map_smul,map_smul,gain_smul _ _ _ (norm_pos_iff.mpr hx),
    gain_smul _ _ _ (norm_pos_iff.mpr hx),gain_unit hm,gain_unit hn]
  exact mul_le_mul_of_nonneg_left
    (channel_gain_le 0 hn (finiteChain (by rw [put_norm,hn])) ha hpq hq hu) (sq_nonneg _)

theorem output_record (hu : u.val ∈ ampli (Fin d) A)
    (ha : Factor A) (hpq : P ≤ Q) (hpr : P ≤ R) (hq : Apart Q A) (hr : Apart R A)
    (hy : ∀ i, Y i ∈ R) (hm : ∀ i, Y i ∈ Q.commutant)
    (ht : ∑ i, star (Y i) * Y i = 1) {x : H} (hx : ‖x‖ = 1) :
    output u x Q - output u x R ≤ ∑ i, gain A P Q (Y i x) := by
  have hn : ‖motion u (put 0 x)‖ = 1 := by rw [LinearIsometryEquiv.norm_map,put_norm,hx]
  have hd (i) : diag (Fin d) (Y i) ∈ (Amplification.lift (Fin d) Q).commutant := by
    have hc : Apart Q.commutant Q := le_rfl
    exact lift_apart (Fin d) hc (diag_mem _ (hm i))
  have he := Read.Event.record_project (ancilla_factor d hx) (apart_ancilla _ Q).symm
    (apart_ancilla _ R).symm (lift_mono _ hpr) (fun i => diag_mem _ (hy i)) hd
    (diag_total _ ht) (motion u (put 0 x))
  have hc (i) : diag (Fin d) (Y i) (motion u (put 0 x)) = motion u (put 0 (Y i x)) := by
    have hk := VonNeumannAlgebra.mem_commutant_iff.mp (ampli_apart (Fin d) hr.symm hu)
      _ (diag_mem _ (hy i))
    change diag (Fin d) (Y i) (u.val (put 0 x)) = u.val (put 0 (Y i x))
    rw [← mul_apply_eq_comp,hk,mul_apply_eq_comp,diag_put]
  rw [gain_unit hn,gain_unit hn] at he
  simp only [hc] at he
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => output_weighted hu ha hpq hq (Y i x)))
  unfold output
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
