module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Definition
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Bias
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! Uniform bounds for a local perturbation and its mean. Only the
coordinates at sites of the source need to be compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
open LayerBridge.Capacity (mean_const_mul)
open FixedCenter.Large.Window (mean_sum)
open FixedCenter.Large.Sign (flip flip_other)

def weight (S : Finset Site) (b : Profile N) : ℝ := ∑ x ∈ S, ∑ i, |b x i|

theorem weight_nonneg (S : Finset Site) (b : Profile N) : 0 ≤ weight S b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem weighted (hs : ∀ x ∉ S, b x = 0) {δ : ℝ} (hd : 0 ≤ δ)
    {z : ↥Λ → Fin N → ℝ} (hz : ∀ x : ↥Λ, x.val ∈ S → ∀ i, |z x i| ≤ δ) :
    |∑ x : ↥Λ, ∑ i, b x.val i * z x i| ≤ weight S b * δ := by
  have hw : (∑ x : ↥Λ, ∑ i, |b x.val i|) ≤ weight S b := by
    rw [Finset.sum_coe_sort Λ (fun x => ∑ i, |b x i|)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := S))
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans_eq ?_
    exact (Finset.sum_subset Finset.subset_union_right fun x _ hx => by simp [hs x hx]).symm
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hw hd))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x.val ∈ S
  · rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hz x hx i) (abs_nonneg _)))
  · simp [hs _ hx]

theorem source_bound (hs : ∀ x ∉ S, b x = 0) (σ : Pattern N Λ) :
    |source Λ b 0 σ| ≤ weight S b := by
  simpa only [source,Pi.zero_apply,zero_mul,sub_zero,mul_one] using
    weighted hs zero_le_one (z := fun x : ↥Λ => fun i => (σ x).val i)
      (fun x _ i => Mixed.abs_component_le x i σ)

theorem source_flip (ha : ∀ x, b x a = 0) (s : ↥Λ → ℤˣ) (σ : Pattern N Λ) :
    source Λ b 0 (flip a s σ) = source Λ b 0 σ := by
  simp only [source,Pi.zero_apply,zero_mul,sub_zero]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = a
  · rw [hi,ha,zero_mul,zero_mul]
  · rw [flip_other s σ x hi]

variable {H G : Pattern N Λ → ℝ}

theorem mean_source (hH : Continuous H) (b : Profile N) :
    mean H (source Λ b 0) = ∑ x : ↥Λ, ∑ i, b x.val i * mean H (bias x i) := by
  let f (x : ↥Λ) (i : Fin N) (σ : Pattern N Λ) := b x.val i * bias x i σ
  have hf (x i) : Continuous (f x i) := continuous_const.mul (LeeYang.continuous_bias _ _)
  have he : source Λ b 0 = fun σ => ∑ x : ↥Λ, ∑ i, f x i σ := by
    funext σ
    simp [source,f,bias]
  rw [he,mean_sum hH _ (fun x σ => ∑ i, f x i σ)
    (fun x => continuous_finsetSum _ fun i _ => hf x i)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mean_sum hH _ (f x) (hf x)]
  exact Finset.sum_congr rfl fun i _ => mean_const_mul H (bias x i) (b x.val i)

theorem mean_change (hs : ∀ x ∉ S, b x = 0) (hH : Continuous H) (hG : Continuous G)
    {δ : ℝ} (hd : 0 ≤ δ) (hz : ∀ x : ↥Λ, x.val ∈ S → ∀ i,
      |mean H (bias x i) - mean G (bias x i)| ≤ δ) :
    |mean H (source Λ b 0) - mean G (source Λ b 0)| ≤ weight S b * δ := by
  simp only [mean_source hH,mean_source hG,← Finset.sum_sub_distrib,← mul_sub]
  exact weighted hs hd (z := fun x i => mean H (bias x i) - mean G (bias x i)) hz

variable {K : Type} [Fintype K] {J : K → ↥Λ → ℝ}

theorem tilt (β : ℝ) (a : Fin N) (w b : Profile N) (J : K → ↥Λ → ℝ) (s : ℝ) :
    Wire.action β a Λ (w+s • b) J =
      fun σ => Wire.action β a Λ w J σ + s * source Λ b 0 σ := by
  funext σ
  have he := Mixed.action_add β Λ w (s • b) 0 (s • (0 : Profile N)) σ
  rw [Mixed.source_smul,smul_zero,add_zero] at he
  rw [Wire.action,Wire.action,he,add_right_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
