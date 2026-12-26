module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Grid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Span

/-! For each possible mirror only a polynomial number of reporting intervals are needed.
The duration is measured in faces with the phase fraction included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Report

variable {S : Finset Site} {K m R r : ℕ} {P : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
  {A D s w : ℝ}

abbrev Interval (K : ℕ) := ℤ × Fin K × Fin K

/-- The deterministic conditions on a test for the order r. -/
structure Valid (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K)
    (A D : ℝ) (R r : ℕ) (v : Interval K) : Prop where
  possible : Possible S A R r v.1
  le : v.2.1 ≤ v.2.2
  short : time step v.2.2 - time step v.2.1 ≤ (r:ℝ)^(-D) * R
  behind : ∀ l ≤ v.2.2, (P.site l).val 0 ≤ v.1

def bin (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (R : ℕ) (X : ℝ)
    (b : ℤ × ℕ) : Finset (Fin K) :=
  univ.filter fun l => (P.site l).val 0 ≤ b.1 ∧
    b.2 * (R/X) ≤ time step l ∧ time step l < (b.2+1 : ℝ) * (R/X)

variable {Ω : Type} [MeasurableSpace Ω] {q : ↥S → Ω → ℝ} {μ : Measure Ω} {Y τ γ c C : ℝ}

theorem face_mono (h : Faces P q μ step R Y τ γ c C) {a b : Fin K} (hab : a ≤ b) :
    (P.site a).val 0 ≤ (P.site b).val 0 := by
  obtain ⟨⟨x,i⟩,rfl⟩ := step.surjective a
  obtain ⟨⟨y,j⟩,rfl⟩ := step.surjective b
  rw [h.site,h.site]
  exact le_of_not_gt fun hxy => hab.not_gt (h.face y x j i hxy)

def span (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (R : ℕ) (X : ℝ)
    (b : ℤ × ℕ) (h : (bin P step R X b).Nonempty) : Interval K :=
  (b.1,(bin P step R X b).min' h,(bin P step R X b).max' h)

theorem valid_span (h : Faces P q μ step R Y τ γ c C) {b : ℤ × ℕ}
    (hb : b.1 ∈ planes S A R r) (hn : (bin P step R ((r:ℝ)^D) b).Nonempty) :
    Valid P step A D R r (span P step R ((r:ℝ)^D) b hn) := by
  let T := bin P step R ((r:ℝ)^D) b
  obtain ⟨h₀,_,h₁⟩ := (mem_filter.mp (T.max'_mem hn)).2
  have h₂ := (mem_filter.mp (T.min'_mem hn)).2.2.1
  refine ⟨possible_of_mem hb,T.min'_le _ (T.max'_mem hn),?_,fun l hl => (face_mono h hl).trans h₀⟩
  rw [Real.rpow_neg (Nat.cast_nonneg r), ← div_eq_inv_mul]
  unfold span
  linarith

open scoped Classical

def boxes (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (A D : ℝ) (R r : ℕ) :
    Finset (ℤ × ℕ) :=
  ((planes S A R r) ×ˢ range (count ((r:ℝ)^D))).filter fun b =>
    (bin P step R ((r:ℝ)^D) b).Nonempty

def intervals (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (A D : ℝ) (R r : ℕ) :
    Finset (Interval K) :=
  (boxes P step A D R r).attach.image fun b =>
    span P step R ((r:ℝ)^D) b.val (by have h := mem_filter.mp b.property; exact h.2)

theorem valid_interval (h : Faces P q μ step R Y τ γ c C) {v : Interval K}
    (hv : v ∈ intervals P step A D R r) : Valid P step A D R r v := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  exact valid_span h (mem_product.mp (mem_filter.mp b.property).1).1 _

theorem interval_count (P : Protocol ↥S K) (step : ↥S × Fin m ≃ Fin K) (R : ℕ)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hr : 1 ≤ r) :
    (#(intervals P step A D R r) : ℝ) ≤ 288 * (r:ℝ)^(A+1+D) := by
  have h : #(intervals P step A D R r) ≤ #(planes S A R r) * count ((r:ℝ)^D) := by
    refine card_image_le.trans ?_
    rw [card_attach]
    exact (card_filter_le _ _).trans_eq (by rw [card_product,card_range])
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul (count_planes _ hA hr) (count_le (Real.one_le_rpow
    (show (1:ℝ) ≤ r by exact_mod_cast hr) hD)) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [Real.rpow_add (Nat.cast_pos.mpr hr) (A+1) D]
  ring

theorem interval_cover {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
    {q : ↥(slab s w R) → Ω → ℝ} (h : Faces P q μ step R Y τ γ c C) (hA : 0 ≤ A)
    (hR : 0 < R) (D : ℝ) (hr : 1 ≤ r) (l : Fin K) (x : Fin r → ↥(slab s w R))
    (hx : ∀ a, ((P.site l).val 0 : ℝ) + gap A R r/2 ≤ (x a).val 0) :
    ∃ v ∈ intervals P step A D R r, v.2.1 ≤ l ∧ l ≤ v.2.2 ∧ Group A R v.1 x := by
  obtain ⟨p,hp,hg,ht⟩ := groups hA hR hr x
  obtain ⟨ht₁,ht₂⟩ := Screen.face_time h l
  have hs := mem_slab.mp (P.site l).property
  have hy : (0:ℝ) < (P.site l).val 0 := by exact_mod_cast hs.2.1
  have hy' : ((P.site l).val 0 : ℝ) ≤ R := by exact_mod_cast (hs.1 0).2
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨k,hk,h₁,h₂⟩ := mesh (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) D) hR
    (hy.le.trans ht₁) (by linarith)
  let b := (p,k)
  have hl : l ∈ bin P step R ((r:ℝ)^D) b :=
    mem_filter.mpr ⟨mem_univ _,ht _ hx,h₁,h₂⟩
  have hb : b ∈ boxes P step A D R r :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem_range.mpr hk⟩,l,hl⟩
  unfold intervals
  exact ⟨_,mem_image_of_mem _ (mem_attach _ ⟨b,hb⟩),min'_le _ _ hl,le_max' _ _ hl,hg⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
