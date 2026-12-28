module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Inverse.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A single positive envelope dominates all truncated inputs through
a prescribed cutoff. Each earlier truncation has its own shift weight,
but the envelope uses the same, longest available prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse

open PowerSeries Selection.Terminal Selection.Linear

variable {ι : Type} [Fintype ι] {r k n N : ℕ} {ρ θ ε B : ℝ}
    {p v : ι → Series} {U : Matrix ι ι Series}

def control (p : ι → Series) (U : Matrix ι ι Series) (v : ι → Series)
    (r N : ℕ) (ρ θ : ℝ) : Scalar :=
  ∑ i, (envelope ρ (p i) +
    ∑ j, envelope ρ (X^r * U i j) * envelope (θ*ρ) (part N (v j)))

theorem control_positive (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    Positive (control p U v r N ρ θ) := by
  exact Positive.sum fun _ => (envelope_positive hρ _).add (Positive.sum fun _ =>
    (envelope_positive hρ _).mul (envelope_positive (mul_nonneg hθ hρ) _))

theorem control_center (hp : ∀ i, constantCoeff (p i) = 0) (hr : 0 < r) :
    constantCoeff (control p U v r N ρ θ) = 0 := by
  have hw (i j) : constantCoeff (X^r * U i j) = 0 := by
    rw [map_mul,map_pow,constantCoeff_X,zero_pow hr.ne',zero_mul]
  simp only [control,map_sum,map_add,envelope_center (hp _),map_mul,
    envelope_center (hw _ _),zero_mul,Finset.sum_const_zero,add_zero]

theorem control_bound (hρ : 0 ≤ ρ) (hθ : θ ∈ Set.Icc (0:ℝ) 1) (hn : 0 < n)
    (hnN : n ≤ N) (k d : ℕ) :
    (∑ i, ‖coeff d (cut p U v r n i)‖ * (θ*ρ)^d) ≤
      θ^(shift r k n d) * coeff d (control p U v r N ρ θ) := by
  have hd := pow_nonneg (mul_nonneg hθ.1 hρ) d
  rw [control,map_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cut,Finset.mul_sum,map_add,map_add,map_sum,map_sum,mul_add,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) hd).trans ?_
  rw [add_mul]
  refine add_le_add (envelope_bound hρ hθ (p i) (shift_le r k hn d)) ?_
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hd).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc (X^r)]
  exact shifted_product hρ hθ (dvd_mul_right _ (U i j)) (v j) hnN k d

def size (ρ : ℝ) (v : ι → Series) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (∑ j, ‖coeff n (v j)‖) * ρ^n

theorem small_part (hρ : 0 ≤ ρ) (hs : size ρ v N ≤ 1) (j : ι) :
    Small (envelope ρ (part N (v j))) 1 := by
  intro L
  refine le_trans ?_ hs
  simp only [mass,size,coeff_envelope,coeff_part,apply_ite norm,norm_zero,ite_mul,zero_mul,
    ← Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range N) ?_ ?_) ?_
  · exact fun d hd => Finset.mem_range.mpr (Finset.mem_filter.mp hd).2
  · exact fun _ _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => ‖coeff d (v i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ j)) (pow_nonneg hρ _)

theorem control_small (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    (hp : ∀ i, Small (envelope ρ (p i)) ε)
    (hu : ∀ i j, Small (envelope ρ (X^r * U i j)) ε)
    (hs : size (θ*ρ) v N ≤ 1)
    (hε : (Fintype.card ι : ℝ) * (ε + Fintype.card ι * ε) ≤ B) :
    Small (control p U v r N ρ θ) B := by
  have ht (i j) : Small (envelope ρ (X^r * U i j) * envelope (θ*ρ) (part N (v j))) ε := by
    simpa only [mul_one] using (hu i j).mul (small_part (mul_nonneg hθ hρ) hs j)
      (envelope_positive hρ _) (envelope_positive (mul_nonneg hθ hρ) _)
  have ha := Small.sum fun i => (hp i).add (Small.sum (ht i))
  intro L
  refine (ha L).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hε

theorem small_tolerance (ι : Type) [Fintype ι] (hB : 0 < B) :
    ∃ ε > (0:ℝ), (Fintype.card ι : ℝ) * (ε + Fintype.card ι * ε) ≤ B := by
  let m := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let ε := B / ((m+1)*(m+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨ε,he,?_⟩
  calc
    m * (ε + m * ε) ≤ (m+1) * ((m+1) * ε) := by nlinarith [mul_nonneg hm he.le]
    _ = B := by
      rw [← mul_assoc,show ε = B / _ from rfl,mul_div_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Inverse
end
