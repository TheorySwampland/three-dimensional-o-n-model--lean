module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Atom
public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Result
import Mathlib.Tactic

/-! Two ways of taking the time-frequency limit of the same real linear
test. One first passes to the width limit on a fixed finite set. The
other uses the full asymmetric fundamental interval at every width. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal

open Filter
open Shape (Power widths)
open Mehler (Label)
open Reading (Full)
open scoped Topology

variable {N : ℕ+} {S : Finset Label} {β ρ m A δ a : ℝ} {r R M : ℕ} [NeZero M]

private theorem term_limits (hd : 0 < δ) (ha : δ < a/16) (hp : Power N β ρ m M δ a)
    (A : ℝ) (r : ℕ) (c : Full N S) (i : Fin N) (v : Slot S) :
    (∀ j, Tendsto (fun L => powerWeight ρ m A r M c i v j *
      Sum.spectral N L β ρ m M δ i (spatial v) j) widths (𝓝 (modelTerm ρ m A r M c i v j))) ∧
    Summable (modelTerm ρ m A r M c i v) ∧
    Tendsto (fun L => ∑ j ∈ times L M, powerWeight ρ m A r M c i v j *
      Sum.spectral N L β ρ m M δ i (spatial v) j) widths
      (𝓝 (∑' j, modelTerm ρ m A r M c i v j)) := by
  have heven : Tendsto (fun L : ℕ+ => 2*L) atTop widths := by
    refine tendsto_inf.mpr ⟨tendsto_atTop_mono (fun L => show L ≤ 2*L from
      le_mul_of_one_le_left' (by decide)) tendsto_id, ?_⟩
    exact tendsto_principal.mpr (.of_forall fun L => even_two_mul L.val)
  have := heven.neBot
  have ht (j : ℤ) : Tendsto (fun L => powerWeight ρ m A r M c i v j *
      Sum.spectral N L β ρ m M δ i (spatial v) j) widths (𝓝 (modelTerm ρ m A r M c i v j)) := by
    have h := (Sum.pointwise_power hp hd (by linarith) i (spatial v) j).const_mul
      (powerWeight ρ m A r M c i v j)
    by_cases hi : i = 0
    · simpa only [modelTerm,ite_eq_left hi,mul_zero] using h
    simpa only [modelTerm,ite_eq_right hi,mul_one_div] using h
  obtain ⟨C,hC⟩ := symbol_bound m A r M c i v
  obtain ⟨g,hg,hg'⟩ := Sum.dominated_power hp hd ha
  let D := C^2 / (M:ℝ) * |m^2/ρ|
  have hb : ∀ᶠ L in widths, ∀ j, ‖powerWeight ρ m A r M c i v j *
      Sum.spectral N L β ρ m M δ i (spatial v) j‖ ≤ D * g j := by
    filter_upwards [hg'] with L hL j
    rw [Real.norm_eq_abs,abs_mul,powerWeight,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ ‖symbol m A r M c i v j‖ ^ 2 / (M:ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hC j) 2) (Nat.cast_nonneg _)) (abs_nonneg _))
      (hL i _ j) (abs_nonneg _) (by unfold D; positivity)
  refine ⟨ht,Summable.of_norm_bounded (hg.mul_left D)
      (fun j => le_of_tendsto (ht j).norm (hb.mono fun _ h => h j)),?_⟩
  refine (tendsto_tsum_of_dominated_convergence (hg.mul_left D) ht hb).congr fun L => ?_
  refine tsum_eq_sum fun j hj => ?_
  rw [Sum.spectral_outside (fun hf => hj (times_iff.mpr hf.1)),mul_zero]

theorem power_limit (hρ : 0 < ρ) (hm : 0 < m) (hA : 0 < A) (hrel : ρ*A = m^2)
    (hd : 0 < δ) (ha : δ < a/16) (hp : Power N β ρ m M δ a)
    (hr : 0 < r) (hR : 0 < R) (hM : r+R = 2*M) (c : Full N S) :
    ∃ q : Finset ℤ → ℝ,
      (∀ B, Tendsto (fun L => power β ρ m A δ r M c L B) widths (𝓝 (q B))) ∧
      Tendsto q atTop (𝓝 (Characteristic.variance ρ r R c)) ∧
      Tendsto (fun L => power β ρ m A δ r M c L (times L M)) widths
        (𝓝 (Characteristic.variance ρ r R c)) := by
  have ht := term_limits hd ha hp A r c
  rw [← model_variance hρ hm hA hrel hr hR hM c]
  refine ⟨fun B => ∑ i, ∑ v : Slot S, ∑ j ∈ B, modelTerm ρ m A r M c i v j,?_,?_,?_⟩
  · intro B
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun v _ =>
      tendsto_finsetSum _ fun j _ => (ht i v).1 j
  · exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun v _ => (ht i v).2.1.hasSum
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun v _ => (ht i v).2.2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Temporal
