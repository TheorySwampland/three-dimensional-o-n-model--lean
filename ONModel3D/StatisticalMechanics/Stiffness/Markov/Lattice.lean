module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Volume
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Decay
import Mathlib.Tactic

/-! The screening estimate in a free region of the lattice, with a constant which
depends only on the temperature and on the number of sites which are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang CenterPlane ExternalField
open Directional (adjacent adjacent_symm card_adjacent)
open scoped InnerProductSpace

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {Λ S A B : Finset Site} {W : Set Site} {κ : Type}
  {T : κ → Finset Site}

/-- The sites next to `A` which are not read themselves. -/
def rim (S A B A' : Finset Site) : Finset Site := A'.biUnion adjacent \ (S ∪ A ∪ B)

/-- The pieces `T` close the obstacle `S` between the neighbors of `A` and of `B`. -/
structure Closed (S A B : Finset Site) (T : κ → Finset Site) (W : Set Site) : Prop where
  left : Disjoint A S
  right : Disjoint B S
  separate : Disjoint B A
  bond : ∀ x ∈ A, ∀ z ∈ B, z ∉ adjacent x
  near : ∀ x ∈ rim S A B A, x ∈ W
  far : ∀ x ∈ rim S A B B, x ∉ W
  close : ∀ x ∈ W, ∀ y ∉ W, y ∈ adjacent x →
    (x ∈ S ∨ ∃ k, x ∈ T k) ∨ (y ∈ S ∨ ∃ k, y ∈ T k)

theorem adjacent_of_grid {x y : ↥Λ} (hxy : grid β Λ x y ≠ 0) : y.val ∈ adjacent x.val := by
  by_contra hn
  exact hxy (ite_eq_right hn)

private theorem mem_rim {A' : Finset Site} {x : ↥Λ} (hx : x ∉ part Λ (S ∪ A ∪ B))
    (hz : ∃ z ∈ part Λ A', grid β Λ x z ≠ 0) : x.val ∈ rim S A B A' := by
  obtain ⟨z,hz,hg⟩ := hz
  rw [mem_part] at hx hz
  exact Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨z.val,hz,adjacent_symm (adjacent_of_grid hg)⟩,hx⟩

theorem Closed.screened (h : Closed S A B T W) (β : ℝ) (Λ : Finset Site) :
    Screened (grid β Λ) (part Λ S) (part Λ A) (part Λ B) (part Λ (S ∪ A ∪ B))
      (fun k => part Λ (T k)) (Subtype.val ⁻¹' W) where
  union := by
    ext x
    simp only [mem_part,Finset.mem_union]
  left := Finset.disjoint_left.mpr fun x hx hx' =>
    Finset.disjoint_left.mp h.left (mem_part.mp hx) (mem_part.mp hx')
  right := Finset.disjoint_left.mpr fun x hx hx' =>
    Finset.disjoint_left.mp h.right (mem_part.mp hx) (mem_part.mp hx')
  separate := Finset.disjoint_left.mpr fun x hx hx' =>
    Finset.disjoint_left.mp h.separate (mem_part.mp hx) (mem_part.mp hx')
  bond x hx z hz := ite_eq_right (h.bond _ (mem_part.mp hx) _ (mem_part.mp hz))
  near x hx hz := h.near _ (mem_rim hx hz)
  far x hx hz := h.far _ (mem_rim hx hz)
  close x hx y hy hg := by
    simp only [mem_part]
    exact h.close _ hx _ hy (adjacent_of_grid hg)

private theorem load_le (hβ : 0 ≤ β) (A' : Finset Site) (x : ↥Λ) :
    load (grid β Λ) (part Λ (S ∪ A ∪ B)) (part Λ A') x ≤
      if x.val ∈ rim S A B A' then β * A'.card else 0 := by
  by_cases h₀ : load (grid β Λ) (part Λ (S ∪ A ∪ B)) (part Λ A') x = 0
  · rw [h₀]
    split_ifs
    exacts [by positivity,le_rfl]
  · have hx : x ∉ part Λ (S ∪ A ∪ B) := fun hx => h₀ (ite_eq_left hx)
    have hz : ∃ z ∈ part Λ A', grid β Λ x z ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h₀ (by simp only [load,ite_eq_right hx]; exact Finset.sum_eq_zero hn)
    rw [ite_eq_left (mem_rim hx hz),load,ite_eq_right hx]
    refine (Finset.sum_le_card_nsmul _ _ β fun z _ => ?_).trans ?_
    · unfold grid Color.coupling
      split_ifs
      exacts [le_rfl,hβ]
    · rw [nsmul_eq_mul,mul_comm]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hβ
      exact Finset.card_le_card_of_injOn Subtype.val (fun z hz => mem_part.mp hz)
        Subtype.val_injective.injOn

private theorem sum_load_le (hβ : 0 ≤ β) (A' : Finset Site) {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x, load (grid β Λ) (part Λ (S ∪ A ∪ B)) (part Λ A') x * f x.val ≤
      β * A'.card * ∑ x ∈ rim S A B A', f x := by
  refine (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_right (load_le hβ A' x) (hf x.val)).trans ?_
  rw [Finset.sum_coe_sort Λ fun x => (if x ∈ rim S A B A' then β * A'.card else 0) * f x]
  simp only [ite_mul,zero_mul]
  rw [← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
    fun x _ _ => mul_nonneg (by positivity) (hf x)

/-- The constant for readings of at most `m` sites. -/
def price (β : ℝ) (m : ℕ) : ℝ := 8 * Real.exp (48 * β * m ^ 2) * (β * m) ^ 2

private theorem card_rim_le (A' : Finset Site) : (rim S A B A').card ≤ 6 * A'.card := by
  refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun x _ => card_adjacent x

theorem free_screen [Fintype κ] (hβ : 0 ≤ β) (hc : Closed S A B T W) {u : SpinSpace N}
    (hu : ‖u‖ = 1) (hue : ⟪u,e.val⟫_ℝ = 0) {m : ℕ} (hA : A.card ≤ m) (hB : B.card ≤ m)
    (hΛ : S ∪ A ∪ B ⊆ Λ) (hT : ∀ k, T k ⊆ Λ) {F G : C(SpinConfiguration N,ℝ)}
    (hF : DependsOn (⇑F) (A : Set Site)) (hG : DependsOn (⇑G) (B : Set Site)) :
    |(∫ σ, F σ * G σ ∂(freeLaw β e h Λ).toMeasure) -
      overlap (freeLaw β e h Λ) (S : Set Site) F G| ≤
      ‖F‖ * ‖G‖ * price β m * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, ∑ k,
        |overlap (freeLaw β e h Λ) (T k : Set Site) (component u x) (component u y)| := by
  let J := grid β Λ
  let k₀ : ↥Λ → SpinSpace N := fun _ => h • e.val
  let U := part Λ (S ∪ A ∪ B)
  have hSΛ : S ⊆ Λ := fun x hx => hΛ (by simp [hx])
  have hAΛ : A ⊆ Λ := fun x hx => hΛ (by simp [hx])
  have hBΛ : B ⊆ Λ := fun x hx => hΛ (by simp [hx])
  have hfin := finite_screen (h := k₀) (grid_symm β Λ) (grid_nonneg hβ Λ) hu
    (fun x => by rw [real_inner_smul_right,hue,mul_zero]) (hc.screened β Λ)
    (continuous_inside e Λ F) (continuous_inside e Λ G) (inside_dependsOn hAΛ hF)
    (inside_dependsOn hBΛ hG) (fun η => F.norm_coe_le_norm _) (fun η => G.norm_coe_le_norm _)
    (norm_nonneg F) (norm_nonneg G)
  let q (x y : Site) : ℝ := ∑ k,
    |overlap (freeLaw β e h Λ) (T k : Set Site) (component u x) (component u y)|
  have hq (x y : Site) : 0 ≤ q x y := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hcomp (x : ↥Λ) : inside e Λ (component u x.val) = Predict.coord u x := by
    funext η
    change ⟪u,(fillRegion Λ (fun _ => e) η x.val).val⟫_ℝ = ⟪u,(η x).val⟫_ℝ
    simp [fillRegion]
  let P (x y : ↥Λ) : ℝ := ∑ k, Predict.overlap J k₀ (part Λ (T k)) (Predict.coord u x)
    (Predict.coord u y)
  have hpair (x y : ↥Λ) : P x y ≤ q x.val y.val := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [overlap_free (hT k),hcomp,hcomp]
    exact le_abs_self _
  have hsum : ∑ x, ∑ y, load J U (part Λ A) x * load J U (part Λ B) y * P x y ≤
      (β * m) ^ 2 * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, q x y := by
    have h₁ (x : ↥Λ) : ∑ y, load J U (part Λ A) x * load J U (part Λ B) y * P x y ≤
        load J U (part Λ A) x * (β * B.card * ∑ y ∈ rim S A B B, q x.val y) := by
      have h₂ := sum_load_le (Λ := Λ) (S := S) (A := A) (B := B) hβ B (hq x.val)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂
        (load_nonneg (grid_nonneg hβ Λ) U (part Λ A) x))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpair x y) (mul_nonneg
        (load_nonneg (grid_nonneg hβ Λ) U (part Λ A) x)
          (load_nonneg (grid_nonneg hβ Λ) U (part Λ B) y))
    refine (Finset.sum_le_sum fun x _ => h₁ x).trans ?_
    have h₃ := sum_load_le (Λ := Λ) (S := S) (A := A) (B := B) hβ A
      (f := fun x => ∑ y ∈ rim S A B B, q x y) fun x => Finset.sum_nonneg fun y _ => hq x y
    have h₄ : ∑ x, load J U (part Λ A) x * (β * B.card * ∑ y ∈ rim S A B B, q x.val y) =
        β * B.card * ∑ x, load J U (part Λ A) x * ∑ y ∈ rim S A B B, q x.val y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    rw [h₄]
    refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
    have h₅ : 0 ≤ ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, q x y :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hq x y
    have hA' : (A.card : ℝ) ≤ m := Nat.cast_le.mpr hA
    have hB' : (B.card : ℝ) ≤ m := Nat.cast_le.mpr hB
    have h₆ : β * B.card * (β * A.card) ≤ (β * m) ^ 2 := by
      rw [sq]
      gcongr
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₆ h₅
  have hcost : cost J U (part Λ A) (part Λ B) ≤ 4 * Real.exp (48 * β * m ^ 2) := by
    have h₁ {A' : Finset Site} (hA' : A'.card ≤ m) :
        ∑ x, load J U (part Λ A') x ≤ 6 * β * m ^ 2 := by
      have h₂ := sum_load_le (Λ := Λ) (S := S) (A := A) (B := B) hβ A' (f := fun _ => 1)
        fun _ => zero_le_one
      simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at h₂
      refine h₂.trans ?_
      have h₃ : ((rim S A B A').card : ℝ) ≤ 6 * A'.card := by exact_mod_cast card_rim_le A'
      have h₄ : (A'.card : ℝ) ≤ m := Nat.cast_le.mpr hA'
      calc β * A'.card * (rim S A B A').card ≤ β * m * (6 * m) := by gcongr; linarith
        _ = _ := by ring
    rw [cost]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    linarith [h₁ hA,h₁ hB]
  have h₁ : (∫ σ, F σ * G σ ∂(freeLaw β e h Λ).toMeasure) =
      mean (spins J k₀) fun η => inside e Λ F η * inside e Λ G η := integral_free β e h Λ (F*G)
  rw [h₁,overlap_free hSΛ]
  refine hfin.trans ?_
  have hQ : 0 ≤ ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, q x y :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hq x y
  have hcost0 : 0 ≤ cost J U (part Λ A) (part Λ B) := by unfold cost; positivity
  calc _ ≤ 2 * ‖F‖ * ‖G‖ * cost J U (part Λ A) (part Λ B) *
        ((β * m) ^ 2 * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, q x y) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 2 * ‖F‖ * ‖G‖ * (4 * Real.exp (48 * β * m ^ 2)) *
        ((β * m) ^ 2 * ∑ x ∈ rim S A B A, ∑ y ∈ rim S A B B, q x y) := by gcongr
    _ = _ := by
        rw [price]
        ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
