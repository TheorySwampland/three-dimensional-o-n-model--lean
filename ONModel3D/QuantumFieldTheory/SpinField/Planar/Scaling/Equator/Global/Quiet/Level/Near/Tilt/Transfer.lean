module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Tilt.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximate angular sums in the original law. Their common
square-exponential estimate in the background law then transfers
convergence to that law, with no loss in the size of the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt

open Critical Filter MeasureTheory Real
open Rigid.Special.Axis.Margin.PlaneWord (integral_product_limit)
open Planar.Recovery.Plane (space)
open scoped Topology

variable {P Q : FieldLaw 2} {u : Field 2 → ℝ} {σ s : ℝ}

theorem fourth (hσ : 0 < σ) (h : Tame P.toMeasure rate σ u) :
    Integrable (fun w => u w^4) P.toMeasure ∧
    (∫ w, u w^4 ∂P.toMeasure) ≤ 16*σ^4/rate^2 := by
  have hp (w) : |u w| ≤ if 0 < |u w| then |u w| else 0 := by
    split
    · exact le_rfl
    next hh => exact le_of_not_gt hh
  simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,neg_zero,exp_zero,mul_one]
    using h.tail rate_pos hσ le_rfl h.measurable hp

theorem square (hσ : 0 < σ) (h : Tame P.toMeasure rate σ u) : MemLp u 2 P.toMeasure := by
  rw [memLp_two_iff_integrable_sq h.measurable]
  refine ((fourth hσ h).1.add (integrable_const (1:ℝ))).mono'
    (h.measurable.pow 2) (.of_forall fun w => ?_)
  change ‖u w^2‖ ≤ u w^4 + 1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  linarith only [sq_nonneg (u w^2 - 1),sq_nonneg (u w)]

theorem norm_limit {Z : ℕ → Lp ℝ 2 P.toMeasure} {U : Lp ℝ 2 P.toMeasure}
    (hσ : 0 < σ) (hZ : ∀ n, Tame P.toMeasure rate σ (Z n))
    (hU : Tame P.toMeasure rate σ U)
    (he : ∀ᵐ w ∂P.toMeasure, Tendsto (fun n => Z n w) atTop (𝓝 (U w))) :
    Tendsto (fun n => ‖U-Z n‖^2) atTop (𝓝 0) := by
  let F := fun n (_ : Unit) (w : Field 2) => (U w-Z n w)^2
  have hm (n i) : AEStronglyMeasurable (F n i) P.toMeasure :=
    (hU.measurable.sub (hZ n).measurable).pow 2
  have ht (i : Unit) : TendstoInMeasure P.toMeasure (fun n => F n i) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => hm n i) ?_
    filter_upwards [he] with w hw
    simpa only [F,sub_self,zero_pow (by decide : 2 ≠ 0)] using (hw.const_sub (U w)).pow 2
  have hb (n : ℕ) :
      Integrable (fun w => (∏ i, F n i w)^2) P.toMeasure ∧
      (∫ w, (∏ i, F n i w)^2 ∂P.toMeasure) ≤ 16*(2*σ)^4/rate^2 := by
    have hh : Tame P.toMeasure rate (2*σ) (fun w => U w - Z n w) :=
      hU.add rate_pos (Polar.tame_neg (hZ n) |>.congr (Lp.coeFn_neg _))
    simpa [F,← pow_mul] using fourth (by positivity) hh
  have hl := (integral_product_limit (v := fun _ _ => 0) hm ht hb).2
  simpa [F,norm_sq_sub_eq] using hl

theorem total_transfer {N : ℕ} {Y : Fin N → Lp ℝ 2 Q.toMeasure}
    {Z : Fin N → Lp ℝ 2 P.toMeasure}
    (hac : P.toMeasure ≪ Q.toMeasure) (hz : ∀ i, ⇑(Z i) =ᵐ[P.toMeasure] ⇑(Y i)) :
    ⇑(Fan.total Z) =ᵐ[P.toMeasure] ⇑(Fan.total Y) := by
  filter_upwards [Fan.total_ae Z,(Fan.total_ae Y).filter_mono hac.ae_le,
    ae_all_iff.mpr hz] with w h₁ h₂ h₃
  rw [h₁,h₂]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => h₃ i)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {J : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

/-- The norm is tested only before tilting. -/
def Original (M : VonNeumannAlgebra H) (J : space Q →ₗᵢ[ℂ] H) (P : FieldLaw 2)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (s σ : ℝ) (u : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (Y : Fin N → Lp ℝ 2 Q.toMeasure),
    0 < N ∧ (∀ i, RayAction M J (Y i)) ∧ (∀ i, Tame P.toMeasure rate σ (Fan.rotated ht s Y i)) ∧
      ‖u-Fan.total (Fan.rotated ht s Y)‖ ≤ ε

theorem Original.transfer {U : Lp ℝ 2 Q.toMeasure} (h : Original M J P ht s σ U)
    (hac : P.toMeasure ≪ Q.toMeasure) (hσ : 0 < σ) :
    Tame P.toMeasure rate (π*σ) U ∧ Grid M J P ht s σ U := by
  choose N Y hn hY hZ he using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  let V := fun n => Fan.rotated ht s (Y n)
  let Z := fun n i => (square hσ (hZ n i)).toLp _
  have h₀ (n) (i) : ⇑(Z n i) =ᵐ[P.toMeasure] ⇑(V n i) := MemLp.coeFn_toLp _
  have h₁ (n) (i) : Tame P.toMeasure rate σ (Z n i) := (hZ n i).congr (h₀ n i).symm
  have h₂ : Tendsto (fun n => Fan.total (V n)) atTop (𝓝 U) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm,dist_eq_norm]; exact he n)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp h₂).exists_seq_tendsto_ae
  have h₃ : ∀ᵐ w ∂P.toMeasure, Tendsto (fun n => Fan.total (Z (j n)) w) atTop (𝓝 (U w)) := by
    filter_upwards [hac.ae_le hj,ae_all_iff.mpr fun n => total_transfer hac (h₀ (j n))]
      with w hw hw'
    exact hw.congr fun n => (hw' n).symm
  have hb (n) := Fan.total_tame (hn (j n)) (h₁ (j n))
  have hu : Tame P.toMeasure rate (π*σ) U :=
    Tame.limit hb ((Lp.aestronglyMeasurable U).mono_ac hac) h₃
  refine ⟨hu,fun ε hε => ?_⟩
  let u := (square (mul_pos pi_pos hσ) hu).toLp _
  have huu : ⇑u =ᵐ[P.toMeasure] ⇑U := MemLp.coeFn_toLp _
  have hh := norm_limit (mul_pos pi_pos hσ) hb (hu.congr huu.symm) (by
    filter_upwards [h₃,huu] with w hw hw' using hw'.symm ▸ hw)
  obtain ⟨n,hn'⟩ := (hh.eventually_lt_const (sq_pos_of_pos hε)).exists
  exact ⟨N (j n),Y (j n),Z (j n),u,hn (j n),hY (j n),h₀ (j n),h₁ (j n),huu,
    le_of_sq_le_sq hn'.le hε.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Tilt
end
