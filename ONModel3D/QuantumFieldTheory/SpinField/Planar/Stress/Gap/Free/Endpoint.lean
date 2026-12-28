module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Magnetic bounds near both exceptional positions

At the finite insertion the extra weight stays bounded. At the chart
pole the distance to the second insertion is reciprocal to the new
radius. Its decay cancels all but δ−1/2 of the magnetic weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Motion

variable {m : ℕ} {z : Fin m → Space} {p a : Space} {δ : ℝ}
    {F : (Fin m → Space) → ℝ}

def translated (z : Fin m → Space) (t : Space) (i : Fin m) : Space := z i+t

def original (p : Space) (z : Fin m → Space) (t : Space) : Fin m → Space :=
  fromChart p ∘ translated z t

def response (p : Space) (δ : ℝ) (F : (Fin m → Space) → ℝ)
    (z : Fin m → Space) (t : Space) := pull p δ F (translated z t)

def rest (p : Space) (δ : ℝ) (z : Fin m → Space) (i : Fin m) (t : Space) :=
  ∏ j ∈ Finset.univ.erase i, ‖z j+t+p‖^(-2*δ)

theorem rest_bound (δ : ℝ) (i : Fin m) (ha : ∀ j, j ≠ i → z j+a ≠ -p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] a, rest p δ z i t ≤ C := by
  have ht : Tendsto (rest p δ z i) (𝓝 a) (𝓝 (rest p δ z i a)) := by
    unfold rest
    refine tendsto_finsetProd _ fun j hj => ?_
    have hne : z j+a+p ≠ 0 := fun h => ha j (Finset.mem_erase.mp hj).1
      (eq_neg_of_add_eq_zero_left h)
    exact ((((tendsto_const_nhds.add tendsto_id).add tendsto_const_nhds).norm).rpow_const
      (Or.inl (norm_ne_zero_iff.mpr hne)))
  refine ⟨max 1 (rest p δ z i a + 1),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  exact ((ht.eventually_lt_const (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))).mono
    (fun _ h => h.le)).filter_mono nhdsWithin_le_nhds

theorem response_bound (i : Fin m) {t : Space} {C : ℝ} (hc : rest p δ z i t ≤ C)
    {M : ℝ} (hf : |F (original p z t)| ≤ M) :
    |response p δ F z t| ≤ ‖z i+t+p‖^(-2*δ) * (C*M) := by
  rw [response,pull,abs_mul,abs_of_nonneg (weights_nonneg _ _ _),weights,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),mul_assoc]
  have h0 : 0 ≤ rest p δ z i t := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul hc hf (abs_nonneg _) (h0.trans hc))
    (Real.rpow_nonneg (norm_nonneg _) _)

/-- Original-coordinate bounds before applying magnetic weights. -/
structure EndBounds (p : Space) (δ : ℝ) (F : (Fin m → Space) → ℝ)
    (z : Fin m → Space) : Prop where
  near : ∀ i, ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (-z i),
    |F (original p z t)| ≤ M * ‖fromChart p (z i+t)‖^(-(3+δ))
  far : ∀ i, ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝[≠] (-p-z i),
    |F (original p z t)| ≤ M * dist (fromChart p (z i+t)) p ^ (-(δ+1/2))

theorem EndBounds.second (h : EndBounds p δ F z) (hz : Function.Injective z)
    (i : Fin m) : OrderAt (response p δ F z) (-p-z i) (δ-1/2) := by
  have ha (j : Fin m) (hj : j ≠ i) : z j + (-p-z i) ≠ -p := by
    intro he
    have hdiff : z j-z i = 0 := by
      calc
        _ = (z j + (-p-z i)) + p := by abel
        _ = 0 := by rw [he,neg_add_cancel]
    exact hj (hz (sub_eq_zero.mp hdiff))
  obtain ⟨C,hC,hc⟩ := rest_bound δ i ha
  obtain ⟨M,hM,hm⟩ := h.far i
  refine ⟨C*M,mul_pos hC hM,?_⟩
  filter_upwards [hc,hm,self_mem_nhdsWithin] with t ht hu hne
  refine (response_bound i ht hu).trans_eq ?_
  have he : dist t (-p-z i) = ‖z i+t+p‖ := by rw [dist_eq_norm]; congr 1; abel
  have hp : 0 < ‖z i+t+p‖ := he ▸ (dist_pos.mpr hne)
  have hv : ‖z i+t+p‖^(-2*δ) * ((‖z i+t+p‖⁻¹)^(-(δ+1/2))) =
      ‖z i+t+p‖^(-(δ-1/2)) := by
    rw [Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_add hp]
    congr 1
    ring
  rw [distance_second,he,← hv]
  ring

theorem EndBounds.first (h : EndBounds p δ F z) (hp : ‖p‖ = 1) (hz : Generic p z)
    (i : Fin m) : OrderAt (response p δ F z) (-z i) (3+δ) := by
  have ha (j : Fin m) (_ : j ≠ i) : z j + -z i ≠ -p := by
    intro he
    exact hz i j (by
      rw [← neg_inj,neg_sub,sub_eq_add_neg]
      exact he)
  obtain ⟨C,hC,hc⟩ := rest_bound δ i ha
  obtain ⟨M,hM,hm⟩ := h.near i
  have hn : Tendsto (fun t : Space => ‖z i+t+p‖) (𝓝[≠] (-z i)) (𝓝 1) := by
    have ht : Tendsto (fun t : Space => t) (𝓝[≠] (-z i)) (𝓝 (-z i)) := nhdsWithin_le_nhds
    simpa only [add_neg_cancel,zero_add,hp] using
      ((ht.const_add (z i)).add_const p).norm
  have hq := hn.rpow_const (p := 3-δ) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at hq
  refine ⟨2*(C*M),by positivity,?_⟩
  filter_upwards [hc,hm,hn.eventually_const_lt one_pos,
    hq.eventually_lt_const one_lt_two] with t ht hu ht' hq'
  refine (response_bound i ht hu).trans ?_
  have he : dist t (-z i) = ‖z i+t‖ := by rw [dist_eq_norm,sub_neg_eq_add,add_comm]
  have hn' : z i+t ≠ -p := fun h =>
    ht'.ne' (by simp only [h,neg_add_cancel,norm_zero])
  have hv : ‖z i+t+p‖^(-2*δ) * (‖z i+t+p‖^(-(3+δ)))⁻¹ = ‖z i+t+p‖^(3-δ) := by
    rw [← Real.rpow_neg ht'.le,← Real.rpow_add ht']
    congr 1
    ring
  rw [distance_first hp hn',he,Real.div_rpow (norm_nonneg _) ht'.le,div_eq_mul_inv]
  calc
    _ = ‖z i+t+p‖^(3-δ) * (C*M) * ‖z i+t‖^(-(3+δ)) := by rw [← hv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq'.le (mul_pos hC hM).le) (Real.rpow_nonneg (norm_nonneg _) _)

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
