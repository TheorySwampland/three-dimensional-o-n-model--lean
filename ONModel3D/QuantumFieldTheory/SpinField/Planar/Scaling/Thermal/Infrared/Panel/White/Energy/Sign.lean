module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Magnetic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A single magnetic answer pays the corresponding conditional reward. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign

open MeasureTheory
open Stress.Fixed.Gap.Report (Test)
open Equator.Window.Ramp.Budget.Trial
local notation "Ω" => SpinConfiguration 2

private theorem score_sum (m : Ω → Fin 2 → ℝ) (θ : ℝ) (σ : Ω) (f z : ℝ)
    (w : Fin 2 → ℝ) :
    (∑ y : Answer.Bit, Answer.density m θ y σ *
      (2 * f * (z + Relay.sign y.2 * w y.1) - (z + Relay.sign y.2 * w y.1)^2)) =
    (2 * f * z - z^2) + ∑ i, ((f-z) * (θ * m σ i * w i) - (1/2) * w i^2) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Answer.density,
    Relay.sign]
  ring

private theorem coordinate (μ : Measure Ω) [IsFiniteMeasure μ] (L C : Finset Site)
    {f v : Ω → ℝ} (hf : Test f 1) (hv : Test v 1) (hC : DependsOn v (C : Set Site)) :
    let z := predict μ L f
    let g := residual μ L (L ∪ C) f
    let w := predict μ L (fun σ => g σ * v σ)
    (∫ σ, (f σ - z σ) * (v σ * w σ) ∂μ) = ∫ σ, w σ^2 ∂μ := by
  dsimp only
  let z := predict μ L f
  let p := predict μ (L ∪ C) f
  let g := residual μ L (L ∪ C) f
  let w := predict μ L (fun σ => g σ * v σ)
  let k := fun σ => v σ * w σ
  change (∫ σ, (f σ - z σ) * k σ ∂μ) = ∫ σ, w σ^2 ∂μ
  have hg := (residual_test μ L (L ∪ C) hf).mul hv
  have hk := hv.mul (predict_test μ L hg)
  have hl : DependsOn k (↑(L ∪ C) : Set Site) := by
    intro σ τ h
    exact congrArg₂ (· * ·)
      (hC fun j hj => h j (Finset.mem_union_right _ hj))
      (predict_local μ L _ fun j hj => h j (Finset.mem_union_left _ hj))
  calc
    (∫ σ, (f σ - z σ) * k σ ∂μ) = ∫ σ, (p σ - z σ) * k σ ∂μ := by
      simp only [sub_mul]
      rw [integral_sub ((hf.mul hk).integrable μ)
          (((predict_test μ L hf).mul hk).integrable μ),
        integral_sub (((predict_test μ (L ∪ C) hf).mul hk).integrable μ)
          (((predict_test μ L hf).mul hk).integrable μ), pair μ hf hk hl]
    _ = ∫ σ, (g σ * v σ) * w σ ∂μ := by
      simp only [g, residual, p, z, k, mul_assoc]
    _ = ∫ σ, w σ^2 ∂μ := pair_self μ L hg

/-- Evaluate the four possible replies with the old predictor plus a signed
coordinate of the predicted magnetic residual. -/
theorem reward_le (μ : Measure Ω) [IsFiniteMeasure μ] (L C : Finset Site)
    {f : Ω → ℝ} {m : Ω → Fin 2 → ℝ} {θ : ℝ}
    (hf : Test f 1) (hm : ∀ i, Test (fun σ => θ * m σ i) 1)
    (hC : ∀ i, DependsOn (fun σ => θ * m σ i) (C : Set Site)) :
    (∫ σ, Compare.reward (posterior μ L σ) (residual μ L (L ∪ C) f) m θ ∂μ) ≤
      (∑ y : Answer.Bit, benefit (Answer.weight μ m θ y) L f) - benefit μ L f := by
  let z := predict μ L f
  let g := residual μ L (L ∪ C) f
  let v (i : Fin 2) (σ : Ω) := θ * m σ i
  let w (i : Fin 2) := predict μ L (fun σ => g σ * v i σ)
  let q (y : Answer.Bit) (σ : Ω) := z σ + Relay.sign y.2 * w y.1 σ
  have hz : Test z 1 := predict_test μ L hf
  have hg : Test g 2 := residual_test μ L (L ∪ C) hf
  have hw (i) : Test (w i) (2*1) := predict_test μ L (hg.mul (hm i))
  have hq (y) : Test (q y) (1 + 2*1) := by
    refine ⟨hz.1.add (measurable_const.mul (hw y.1).1), fun σ => ?_⟩
    have hs : |Relay.sign y.2| = 1 := Relay.abs_answer (fun _ => y.2) 0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hs, one_mul]
    exact add_le_add (hz.2 σ) ((hw y.1).2 σ)
  have hlocal (y : Answer.Bit) : DependsOn (q y) (L : Set Site) := by
    intro σ τ h
    exact congrArg₂ (fun a b => a + Relay.sign y.2 * b)
      (predict_local μ L f h) (predict_local μ L _ h)
  have htrial :
      (∑ y : Answer.Bit, utility (Answer.weight μ m θ y) f (q y)) ≤
        ∑ y : Answer.Bit, benefit (Answer.weight μ m θ y) L f :=
    Finset.sum_le_sum fun y _ => best (Answer.weight μ m θ y) hf (hq y) (hlocal y)
  let u (y : Answer.Bit) (σ : Ω) := 2*f σ*q y σ - (q y σ)^2
  let base (σ : Ω) := 2*f σ*z σ - z σ^2
  let gain (i : Fin 2) (σ : Ω) := (f σ-z σ) * (v i σ*w i σ) - (1/2)*w i σ^2
  have hi (y : Answer.Bit) : Integrable (fun σ => Answer.density m θ y σ * u y σ) μ := by
    have hd := Answer.density_test hm y
    convert (((hd.mul (hf.mul (hq y))).integrable μ).const_mul 2).sub'
      ((hd.mul ((hq y).mul (hq y))).integrable μ) using 1
    funext σ
    dsimp [u]
    ring
  have hb : Integrable base μ := by
    simpa only [base, mul_assoc, sq] using
      (((hf.mul hz).integrable μ).const_mul 2).sub' ((hz.mul hz).integrable μ)
  have hsquare (i : Fin 2) : Integrable (fun σ => w i σ^2) μ := by
    simpa only [sq] using ((hw i).mul (hw i)).integrable μ
  have hprod (i : Fin 2) : Integrable (fun σ => (f σ-z σ) * (v i σ*w i σ)) μ :=
    ((difference hf hz).mul ((hm i).mul (hw i))).integrable μ
  have hgain (i : Fin 2) : Integrable (gain i) μ :=
    (hprod i).sub' ((hsquare i).const_mul (1/2))
  have hgain_eq (i : Fin 2) : (∫ σ, gain i σ ∂μ) = ∫ σ, (1/2) * w i σ^2 ∂μ := by
    unfold gain
    rw [integral_sub (hprod i) ((hsquare i).const_mul (1/2)),
      coordinate μ L C hf (hm i) (hC i), integral_const_mul]
    ring
  have hreward (σ : Ω) :
      (∑ i : Fin 2, (1/2)*w i σ^2) = Compare.reward (posterior μ L σ) g m θ := by
    have he (i : Fin 2) : w i σ = θ * ∫ τ, g τ * m τ i ∂(posterior μ L σ).toMeasure := by
      simp only [w, v, predict, mul_left_comm (g _), integral_const_mul]
    rw [Compare.reward, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i]
    ring
  have hsum : (∑ y : Answer.Bit, utility (Answer.weight μ m θ y) f (q y)) =
      benefit μ L f + ∫ σ, Compare.reward (posterior μ L σ) g m θ ∂μ := by
    simp only [utility, Answer.integral_weight μ hm]
    rw [← integral_finsetSum _ (fun y _ => hi y)]
    change (∫ σ, ∑ y : Answer.Bit, Answer.density m θ y σ * u y σ ∂μ) = _
    have hpoint (σ : Ω) : (∑ y : Answer.Bit, Answer.density m θ y σ * u y σ) =
        base σ + ∑ i : Fin 2, gain i σ :=
      score_sum m θ σ (f σ) (z σ) (fun i => w i σ)
    simp_rw [hpoint]
    rw [integral_add hb (integrable_finsetSum _ fun i _ => hgain i),
      integral_finsetSum _ (fun i _ => hgain i)]
    simp_rw [hgain_eq]
    rw [← integral_finsetSum _ (fun i _ => (hsquare i).const_mul (1/2))]
    change utility μ f (predict μ L f) + (∫ σ, ∑ i : Fin 2, (1/2)*w i σ^2 ∂μ) = _
    simp_rw [hreward, utility_self μ L hf]
  rw [hsum] at htrial
  exact le_sub_iff_add_le.mpr (by rwa [add_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Sign
end
