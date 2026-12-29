module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Expansion
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local layers of an expansion. The layers of the kernels are charged
with the removed coefficients, and an exponential budget controls every
polynomial weight in the layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset MeasureTheory Reference
open Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {k : ℕ} {d D : ℝ}

theorem Decays.nonneg {f : ∀ r, Word A r → ℝ} (hf : Decays p k d D f) : 0 ≤ D :=
  (tsum_nonneg fun _ => mul_nonneg (Real.exp_pos _).le lpNorm_nonneg).trans hf.bound

private theorem expand_scale (c : ℝ) (f : ∀ r, Word A r → ℝ) (r : ℕ) :
    (Hilbert.tests p).expand (box r) ((c • f) r) = c • (Hilbert.tests p).expand (box r) (f r) := by
  rw [Pi.smul_apply,← Meet.Correction.expand_apply,map_smul,Meet.Correction.expand_apply]

theorem Decays.scale {f : ∀ r, Word A r → ℝ} (hf : Decays p k d D f) (c : ℝ) :
    Decays p k d (|c| * D) (c • f) := by
  have hs (r : ℕ) : layer_size p k (c • f) r = |c| * layer_size p k f r := by
    rw [layer_size,layer_size,expand_scale,← toReal_eLpNorm,
      eLpNorm_congr_ae (Lp.coeFn_smul c _),eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eLpNorm]
    rfl
  have he : (fun r : ℕ => exp (d*(r:ℝ))*layer_size p k (c • f) r) =
      fun r : ℕ => |c| * (exp (d*(r:ℝ))*layer_size p k f r) := by
    funext r
    rw [hs]
    ring
  refine ⟨he ▸ hf.summable.mul_left _,?_⟩
  rw [he,tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.bound (abs_nonneg _)

theorem summed_scale (f : ∀ r, Word A r → ℝ) (c : ℝ) : summed p (c • f) = c • summed p f := by
  unfold summed
  simp only [expand_scale]
  exact tsum_const_smul'' c

/-- An exponential budget controls the cubic weight of the feedback. -/
theorem Decays.weighted (hd : 0 < d) : ∃ C > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : Letters A} {k : ℕ} {D : ℝ} {f : ∀ r, Word A r → ℝ},
    Decays p k d D f → ∀ N : ℕ,
      ∑ l ∈ range N, (1+(l:ℝ))^3*layer_size p k f l ≤ C*D := by
  let C := ((3:ℕ).factorial:ℝ)/d^3*exp d
  refine ⟨C,by unfold C; positivity,fun {A} _ _ _ {p k D f} hf N => ?_⟩
  have hw (l : ℕ) : (1+(l:ℝ))^3 ≤ C*exp (d*l) := by
    have h := polynomial_exp 3 hd (Nat.cast_nonneg (α := ℝ) l)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (2*d*l)).le
    rwa [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one,mul_assoc,← Real.exp_add,
      show -(d*(l:ℝ))+2*d*l = d*l by ring] at h'
  calc
    _ ≤ ∑ l ∈ range N, C*(exp (d*(l:ℝ))*layer_size p k f l) := sum_le_sum fun l _ => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw l) lpNorm_nonneg
    _ ≤ _ := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((hf.summable.sum_le_tsum _ fun l _ => ?_).trans hf.bound)
        (by unfold C; positivity)
      exact mul_nonneg (Real.exp_pos _).le lpNorm_nonneg

namespace Couple

theorem represent {I : Type} [Fintype I] {J : ℕ} {a : ℕ → I → ℝ}
    {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p} {W : ℕ → Hilbert p} {g : ℕ → I → ∀ r, Word A r → ℝ}
    {w : ℕ → ∀ r, Word A r → ℝ} {G ρ : ℕ → ℝ} (hd : 0 < d) (hk : 1 ≤ k)
    (hg : ∀ i < J, ∀ x, Decays p (2*k) d (G i) (g i x))
    (hL : ∀ i < J, ∀ x, summed p (g i x) = L i (Pi.single x 1))
    (hw : ∀ i ≤ J, Decays p (2*k) d (ρ i) (w i)) (hW : ∀ i ≤ J, summed p (w i) = W i) :
    ∃ f : ∀ r, Word A r → ℝ,
      Decays p (2*k) d (∑ i ∈ range J, Fintype.card I*(G i*‖a i‖)+∑ i ∈ range (J+1), ρ i) f ∧
      summed p f = ∑ i ∈ range J, L i (a i)+∑ i ∈ range (J+1), W i := by
  let u (i : ℕ) := ∑ x, a i x • g i x
  have hx (i : ℕ) (hi : i < J) (x : I) (_ : x ∈ univ) :
      Decays p (2*k) d (|a i x| * G i) (a i x • g i x) := (hg i hi x).scale _
  have hu (i : ℕ) (hi : i ∈ range J) : Decays p (2*k) d (Fintype.card I*(G i*‖a i‖)) (u i) := by
    refine (Decays.sum (hx i (mem_range.mp hi)) (by omega)).mono le_rfl le_rfl ?_
    refine (sum_le_card_nsmul univ _ (G i*‖a i‖) fun x _ => ?_).trans_eq ?_
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a i) x) (hg i (mem_range.mp hi) x).nonneg
    · rw [card_univ,nsmul_eq_mul]
  have hu' (i : ℕ) (hi : i ∈ range J) : summed p (u i) = L i (a i) := by
    rw [summed_sum (hx i (mem_range.mp hi)) hd hk,LinearMap.pi_apply_eq_sum_univ (L i) (a i)]
    refine sum_congr rfl fun x _ => ?_
    rw [summed_scale,hL i (mem_range.mp hi)]
    congr 2
    funext y
    simp only [Pi.single_apply,eq_comm]
  have hw' (i : ℕ) (hi : i ∈ range (J+1)) := hw i (Nat.le_of_lt_succ (mem_range.mp hi))
  let v (i : Bool) := if i then ∑ i ∈ range J, u i else ∑ i ∈ range (J+1), w i
  let E (i : Bool) := if i then ∑ i ∈ range J, Fintype.card I*(G i*‖a i‖) else ∑ i ∈ range (J+1), ρ i
  have hv (i : Bool) (_ : i ∈ univ) : Decays p (2*k) d (E i) (v i) := by
    cases i
    · exact Decays.sum hw' (by omega)
    · exact Decays.sum hu (by omega)
  refine ⟨∑ i, v i,?_,?_⟩
  · simpa only [Fintype.sum_bool] using! Decays.sum hv (by omega)
  · rw [summed_sum hv hd hk,Fintype.sum_bool]
    refine congrArg₂ (· + ·) ((summed_sum hu hd hk).trans (sum_congr rfl hu')) ?_
    exact (summed_sum hw' hd hk).trans (sum_congr rfl fun i hi =>
      hW i (Nat.le_of_lt_succ (mem_range.mp hi)))

end Couple
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
