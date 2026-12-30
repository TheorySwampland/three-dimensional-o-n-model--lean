module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Plane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cut by one plane depends on all far ends only by functions with
moments of order one. Each far end is moved separately, the other ends
may touch the start box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private abbrev Crossing (ν : ProbabilityMeasure Ω) (K : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
    (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d)

private theorem count (j : Fin 3) : ∑ h : Fin 3 → Bool with h j = false, |sign h| ≤ (8:ℝ) := by
  simp only [abs_sign,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (card_filter_le _ _).trans (by simp)

private theorem nearer {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K g S : ℕ} (hg : 2 ≤ g) (hS : S ≤ K*g)
    (hx : Crossing ν K C) {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {b : ℤ} (hlr : ∀ i, l i ≤ r i)
    (hs : ∀ i, if e i then t i - l i ≤ S else r i - t i ≤ S)
    (hb : if e j then r j + g ≤ b ∧ b ≤ t j else t j ≤ b ∧ b + g ≤ l j) :
    Tame ν.toMeasure (fun k => 8*C k) fun σ => wedge e l r t σ - wedge e l r (update t j b) σ := by
  have hf (σ : Ω) := wedge_far (e := e) (l := l) (r := r) (t := t) (j := j) (b := b) (hlr j)
    (by split_ifs at hb ⊢ <;> omega) σ
  simp only [hf]
  refine Tame.sum _ hC (count j) fun h₀ _ => hx _ _ j _ _ g S hg ?_ ?_ hS fun i => ?_
  · split_ifs at hb ⊢ <;> omega
  · have := hlr j
    split_ifs at hb ⊢
    · omega
    · rw [update_self]
      omega
  · have hi := hs i
    have hu (x : ℤ) (hx : l j ≤ x ∧ x ≤ r j) : l i ≤ update (ends e h₀ l r) j x i ∧
        update (ends e h₀ l r) j x i ≤ r i := by
      by_cases hij : i = j
      · subst i
        rwa [update_self]
      · rw [update_of_ne hij,ends]
        have := hlr i
        split <;> omega
    have h₁ := hu (l j) ⟨le_rfl,hlr j⟩
    have h₂ := hu (r j) ⟨hlr j,le_rfl⟩
    split_ifs at hi ⊢ <;> omega

/-- One far end of a corner combination, the others are arbitrary. -/
private theorem single {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K g S : ℕ} (hg : 2 ≤ g) (hS : S ≤ K*g)
    (hx : Crossing ν K C) {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {b : ℤ} (hlr : ∀ i, l i ≤ r i)
    (hs : ∀ i, if e i then t i - l i ≤ S else r i - t i ≤ S)
    (hb : if e j then r j + g ≤ b ∧ r j + g ≤ t j ∧ b - l j ≤ S else
      b + g ≤ l j ∧ t j + g ≤ l j ∧ r j - b ≤ S) :
    Tame ν.toMeasure (fun k => 8*C k) fun σ => wedge e l r t σ - wedge e l r (update t j b) σ := by
  by_cases h : if e j then b ≤ t j else t j ≤ b
  · exact nearer hC hg hS hx hlr hs (by split_ifs at h hb ⊢ <;> omega)
  · have hu : update (update t j b) j (t j) = t := by rw [update_idem,update_eq_self]
    have hh := (nearer (e := e) (l := l) (r := r) (t := update t j b) (b := t j) hC hg hS hx hlr (fun i => by
      have := hs i
      by_cases hi : i = j
      · subst i
        rw [update_self]
        split_ifs at hb ⊢ <;> omega
      · rwa [update_of_ne hi]) (by
        rw [update_self]
        split_ifs at h hb ⊢ <;> omega)).mul (-1)
    rw [hu] at hh
    simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_mul] using hh

private theorem band_far (e : Fin 3 → Bool) (t : Site) (j : Fin 3) (p q y : ℤ) (l r : Site) :
    band e (update t j y) j p q l r = band e t j p q l r := by
  funext σ
  rw [band_wedge,band_wedge,update_idem]

/-- The end in the direction of the cut. -/
private theorem end_low {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K g S : ℕ} (hg : 2 ≤ g) (hS : S ≤ K*g)
    (hx : Crossing ν K C) {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {p p' q x : ℤ}
    (hs : ∀ h i, i ≠ j → upper e h l r t i - lower e h l r t i ≤ S) (hp : p ≤ p') (hp' : p' + g ≤ x)
    (hq : x ≤ q) (hq' : q - p ≤ S) : Tame ν.toMeasure (fun k => 8*C k) fun σ =>
      plate e t j p q l r x σ - plate e t j p' q l r x σ := by
  have he (σ : Ω) : plate e t j p q l r x σ - plate e t j p' q l r x σ =
      ∑ h with h j = false, sign h*across (update (lower e h l r t) j p) (update (upper e h l r t) j q)
        j p' x σ := by
    simp only [plate,band,← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [across_eq (by rwa [update_self]) (by rwa [update_self])]
    simp only [tube,update_idem]
    ring
  simp only [he]
  refine Tame.sum _ hC (count j) fun h _ => hx _ _ j _ _ g S hg hp' (by rwa [update_self]) hS fun i => ?_
  by_cases hi : i = j
  · subst i
    rwa [update_self,update_self]
  · rw [update_of_ne hi,update_of_ne hi]
    exact hs h i hi

private theorem end_high {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K g S : ℕ} (hg : 2 ≤ g) (hS : S ≤ K*g)
    (hx : Crossing ν K C) {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {p q q' x : ℤ}
    (hs : ∀ h i, i ≠ j → upper e h l r t i - lower e h l r t i ≤ S) (hq : q' ≤ q) (hq' : x + g ≤ q')
    (hp : p ≤ x) (hp' : q - p ≤ S) : Tame ν.toMeasure (fun k => 8*C k) fun σ =>
      plate e t j p q l r x σ - plate e t j p q' l r x σ := by
  have he (σ : Ω) : plate e t j p q l r x σ - plate e t j p q' l r x σ =
      ∑ h with h j = false, sign h*across (update (lower e h l r t) j p) (update (upper e h l r t) j q)
        j x q' σ := by
    simp only [plate,band,← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [across_eq (by rwa [update_self]) (by rwa [update_self])]
    simp only [tube,update_idem]
    ring
  simp only [he]
  refine Tame.sum _ hC (count j) fun h _ => hx _ _ j _ _ g S hg hq' (by rwa [update_self]) hS fun i => ?_
  by_cases hi : i = j
  · subst i
    rwa [update_self,update_self]
  · rw [update_of_ne hi,update_of_ne hi]
    exact hs h i hi

/-- All far ends of a cut by one plane. -/
theorem tame_plate (hν : IsFreeBoundaryState betaChi ν) (A B : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (s : ℕ) (l r t t' : Site) (j : Fin 3) (p p' q q' x : ℤ), 2 ≤ s →
      (∀ i, l i ≤ r i) → Near A s l → Near A s r → Out e A B s t → Out e A B s t' →
      -(A*s:ℤ) ≤ x ∧ x ≤ A*s → -(B*s:ℤ) ≤ p ∧ p ≤ -((A+1)*s:ℤ) → -(B*s:ℤ) ≤ p' ∧ p' ≤ -((A+1)*s:ℤ) →
      ((A+1)*s:ℤ) ≤ q ∧ q ≤ B*s → ((A+1)*s:ℤ) ≤ q' ∧ q' ≤ B*s →
      Tame ν.toMeasure C fun σ => plate e t j p q l r x σ - plate e t' j p' q' l r x σ := by
  obtain ⟨C,hC,hx⟩ := tame_across hν (2*(A+B))
  refine ⟨fun k => 104*C k,fun k => mul_nonneg (by norm_num) (hC k),?_⟩
  intro e s l r t t' j p p' q q' x hs hlr hl hr ht ht' hX hp hp' hq hq'
  let S := 2*(A+B)*s
  have hS : S ≤ 2*(A+B)*s := le_rfl
  have hSz : (S:ℤ) = 2*(A*s)+2*(B*s) := by simp only [S]; push_cast; ring
  have hA : (0:ℤ) ≤ A*s := by positivity
  have hB : (0:ℤ) ≤ B*s := by positivity
  have hs₀ : (0:ℤ) ≤ s := Int.natCast_nonneg s
  have hA' : ((A+1)*s:ℤ) = A*s+s := by ring
  rw [hA'] at hp hp' hq hq'
  have hends (h : Fin 3 → Bool) (i : Fin 3) : -(A*s:ℤ) ≤ ends e h l r i ∧ ends e h l r i ≤ A*s := by
    have := hl i
    have := hr i
    simp only [ends]
    split_ifs <;> assumption
  have hsize {t : Site} (ht : Out e A B s t) (h : Fin 3 → Bool) (i : Fin 3) :
      upper e h l r t i - lower e h l r t i ≤ S := by
    have h₁ := ht i
    have h₂ := hends h i
    rw [hA'] at h₁
    simp only [upper,lower]
    rw [hSz]
    split_ifs at h₁ ⊢ <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hA,hB]
  have hside {t : Site} (ht : Out e A B s t) (i : Fin 3) {p q : ℤ} (hpq : p ≤ q) (hpq' : q - p ≤ S) :
      Tame ν.toMeasure (fun k => 8*C k) fun σ => band e t j p q l r σ -
        band e (update t i (t' i)) j p q l r σ := by
    by_cases hi : i = j
    · subst i
      simp only [band_far,sub_self]
      exact Tame.zero fun k => mul_nonneg (by norm_num) (hC k)
    have h₁ := single (e := update e j true) (l := update l j p) (r := update r j q) (t := update t j q)
      (j := i) (b := t' i) hC hs hS hx (fun k => by
        by_cases hk : k = j
        · subst k
          rwa [update_self,update_self]
        · rw [update_of_ne hk,update_of_ne hk]
          exact hlr k) (fun k => by
        by_cases hk : k = j
        · subst k
          simp only [update_self,ite_true]
          exact hpq'
        · simp only [update_of_ne hk]
          have h₂ := ht k
          have h₃ := hl k
          have h₄ := hr k
          rw [hA'] at h₂
          rw [hSz]
          split_ifs at h₂ ⊢ <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hA,hB]) (by
        simp only [update_of_ne hi]
        have h₂ := ht i
        have h₃ := ht' i
        have h₄ := hl i
        have h₅ := hr i
        rw [hA'] at h₂ h₃
        rw [hSz]
        split_ifs at h₂ h₃ ⊢ <;> refine ⟨?_,?_,?_⟩ <;>
          linarith only [h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,h₅.1,h₅.2,hA,hB])
    convert h₁ using 2 with σ
    rw [band_wedge,band_wedge,update_comm hi]
  have hmix {t : Site} (ht : Out e A B s t) (i : Fin 3) : Out e A B s (update t i (t' i)) := fun k => by
    by_cases hk : k = i
    · rw [hk,update_self]
      exact ht' i
    · rw [update_of_ne hk]
      exact ht k
  have hlat {t : Site} (ht : Out e A B s t) (i : Fin 3) : Tame ν.toMeasure (fun k => 24*C k) fun σ =>
      plate e t j p q l r x σ - plate e (update t i (t' i)) j p q l r x σ := by
    have a₁ := hside ht i (p := p) (q := q) (by linarith only [hp.2,hq.1,hA,hs₀])
      (by rw [hSz]; linarith only [hp.1,hq.2,hA])
    have a₂ := hside ht i (p := p) (q := x) (by linarith only [hp.2,hX.1,hs₀])
      (by rw [hSz]; linarith only [hp.1,hX.2,hA,hB])
    have a₃ := hside ht i (p := x) (q := q) (by linarith only [hq.1,hX.2,hs₀])
      (by rw [hSz]; linarith only [hq.2,hX.1,hA,hB])
    convert (a₁.sub a₂).sub a₃ using 2 with k σ
    · ring
    · simp only [plate]
      ring
  let t₁ := update t 0 (t' 0)
  let t₂ := update t₁ 1 (t' 1)
  have ht₁ : Out e A B s t₁ := hmix ht 0
  have ht₂ : Out e A B s t₂ := hmix ht₁ 1
  have he : update t₂ 2 (t' 2) = t' := by
    funext i
    fin_cases i <;> simp [t₂,t₁]
  have b₁ := hlat ht 0
  have b₂ := hlat ht₁ 1
  have b₃ := hlat ht₂ 2
  rw [he] at b₃
  have hlow {q : ℤ} (hq : (A*s:ℤ)+s ≤ q ∧ q ≤ B*s) : Tame ν.toMeasure (fun k => 8*C k) fun σ =>
      plate e t' j p q l r x σ - plate e t' j p' q l r x σ := by
    rcases le_total p p' with h | h
    · exact end_low hC hs hS hx (fun h i _ => hsize ht' h i) h (by linarith only [hp'.2,hX.1])
        (by linarith only [hq.1,hX.2,hs₀]) (by rw [hSz]; linarith only [hp.1,hq.2,hA])
    · have := (end_low (j := j) (p := p') (p' := p) (q := q) (x := x) hC hs hS hx (fun h i _ => hsize ht' h i) h
        (by linarith only [hp.2,hX.1]) (by linarith only [hq.1,hX.2,hs₀])
          (by rw [hSz]; linarith only [hp'.1,hq.2,hA])).mul (-1)
      simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_mul] using this
  have hhigh : Tame ν.toMeasure (fun k => 8*C k) fun σ =>
      plate e t' j p' q l r x σ - plate e t' j p' q' l r x σ := by
    rcases le_total q' q with h | h
    · exact end_high hC hs hS hx (fun h i _ => hsize ht' h i) h (by linarith only [hq'.1,hX.2])
        (by linarith only [hp'.2,hX.1,hs₀]) (by rw [hSz]; linarith only [hp'.1,hq.2,hA])
    · have := (end_high (j := j) (p := p') (q := q') (q' := q) (x := x) hC hs hS hx (fun h i _ => hsize ht' h i) h
        (by linarith only [hq.1,hX.2]) (by linarith only [hp'.2,hX.1,hs₀])
          (by rw [hSz]; linarith only [hp'.1,hq'.2,hA])).mul (-1)
      simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_mul] using this
  have hall := (((b₁.add b₂).add b₃).add (hlow hq)).add hhigh
  refine (?_ : Tame ν.toMeasure (fun k => 24*C k+24*C k+24*C k+8*C k+8*C k) _).mono fun k _ => ?_
  · convert hall using 2 with σ
    ring
  · linarith only [hC k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
