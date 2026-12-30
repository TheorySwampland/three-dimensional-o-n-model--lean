module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Next
import Mathlib.Tactic.Linarith

/-! Tails of the local counts at one level and at two levels, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable {β : ℝ}

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site} {u v m Δ : ℕ} {x y Λ : ℝ}

/-- Joint survival of a family of different centers at their own levels. -/
theorem family_survival {κ : Type} [Fintype κ] {g : κ → ↥(t.B U)} (hg : Function.Injective g)
    {n : κ → ℕ} (hn : ∀ i, n i ≤ t.f) :
    (t.exits U).real {z | ∀ i, g i ∈ t.alive (n i) z} = ∏ i, t.survival (n i) := by
  classical
  have h := t.joint_survival (univ.image g) (Function.extend g n 0) (fun b hb => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    rw [hg.extend_apply]
    exact hn i)
  rw [prod_image hg.injOn] at h
  simp only [hg.extend_apply,forall_mem_image,mem_univ,true_imp_iff] at h
  simpa only [t.mem_alive] using h

/-- Many surviving centers in one ball are unlikely. -/
theorem single_tail (ω : t.Ω U) (hu : u ≤ t.f) (b : ↥(t.B U)) (x : ℝ) (hl : 0 < Λ)
    (hm : 2 * (m:ℝ) ≤ Λ) :
    (t.exits U).real {z | Λ * (1 + t.crowd u x) < ((t.nearby ω z u b x).card : ℝ)} ≤
      (250/Λ)^m := by
  classical
  have hc := t.crowd_nonneg u x
  have hs := (t.survival_pos u).le
  have hk : 0 < Λ * (1 + t.crowd u x) / 2 := by positivity
  have h := Count.moment_tail (P := t.exits U) (T := t.around ω b x) (C := fun a b => a ≠ b)
    (A := fun a => {z | a ∈ t.alive u z}) (H := fun z => t.nearby ω z u b x) (m := m) (L := 1)
    (fun z e => by rw [t.nearby_eq,mem_filter]; rfl) hs hk (fun s hs => by
      have hi : Function.Injective s := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (Count.mem_tuples.mp hs).2 i j h hij
        · exact (Count.mem_tuples.mp hs).2 j i h hij.symm
      exact (t.family_survival hi (n := fun _ => u) fun _ => hu).le.trans_eq (by
        rw [prod_const,card_univ,Fintype.card_fin]))
    (G := {z | Λ * (1 + t.crowd u x) < ((t.nearby ω z u b x).card : ℝ)})
    (fun z _ a _ => ⟨{a},card_singleton a |>.le,fun e _ he => mem_singleton.mpr (not_not.mp he)⟩)
    (fun z hz => by
      have hz' : Λ * (1 + t.crowd u x) < ((t.nearby ω z u b x).card : ℝ) := hz
      refine le_trans ?_ hz'.le
      push_cast
      linarith only [hm,mul_nonneg hl.le hc])
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  rw [div_le_div_iff₀ hk hl]
  have h₁ := mul_le_mul_of_nonneg_right (t.around_all ω b x) hs
  have h₂ : 125 * (1 + N^(t.δ-3+3*x)) * t.survival u ≤ 125 * (1 + t.crowd u x) := by
    unfold crowd
    linarith only [t.survival_le hu]
  linarith only [mul_le_mul_of_nonneg_right (h₁.trans h₂) hl.le]

/-- Ordered pairs of retained centers at the two distances. -/
def couples (ω : t.Ω U) (b : ↥(t.B U)) (y x : ℝ) :=
  (t.around ω b y ×ˢ t.around ω b y).filter fun p =>
    p.1 ≠ p.2 ∧ dist (Geometry.location t.r ω p.1) (Geometry.location t.r ω p.2) ≤ t.r * N^x

theorem pairs_eq (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) (y x : ℝ) :
    t.pairs ω z u v b y x =
      (t.couples ω b y x).filter fun p => p.1 ∈ t.alive u z ∧ p.2 ∈ t.alive v z := by
  ext p
  simp only [pairs,couples,nearby_eq,mem_filter,mem_product]
  tauto

theorem couples_card (ω : t.Ω U) (u v : ℕ) (b : ↥(t.B U)) (hxy : x ≤ y) :
    ((t.couples ω b y x).card : ℝ) * (t.survival u * t.survival v) ≤
      15625 * (t.crowd u y * t.crowd v x) := by
  classical
  have hcu := t.crowd_nonneg u y
  have hcv := t.crowd_nonneg v x
  rcases (t.couples ω b y x).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨hp,hne,hd⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have hx := t.side_le ω (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne hd
  have hy := hx.trans (Real.rpow_le_rpow_of_exponent_le t.size.one hxy)
  have hsub : t.couples ω b y x ⊆
      (t.around ω b y).biUnion fun a => (t.around ω a x).image fun c => (a,c) := by
    intro q hq
    obtain ⟨hq,-,hd⟩ := mem_filter.mp hq
    obtain ⟨h₁,h₂⟩ := mem_product.mp hq
    refine mem_biUnion.mpr ⟨q.1,h₁,mem_image.mpr ⟨q.2,mem_filter.mpr
      ⟨(mem_filter.mp h₂).1,?_⟩,rfl⟩⟩
    rwa [dist_comm]
  have hc : ((t.couples ω b y x).card : ℝ) ≤
      125 * N^(t.δ-3+3*y) * (125 * N^(t.δ-3+3*x)) := by
    refine (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (125 * N^(t.δ-3+3*x)) fun a _ =>
      (Nat.cast_le.mpr card_image_le).trans (t.around_large ω a hx)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (t.around_large ω b hy)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg t.size.base.le _))
  refine (mul_le_mul_of_nonneg_right hc
    (mul_nonneg (t.survival_pos u).le (t.survival_pos v).le)).trans_eq ?_
  unfold crowd
  ring

/-- Two pairs without a common center. -/
def free (p q : ↥(t.B U) × ↥(t.B U)) : Prop :=
  p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

private theorem free_survival (ω : t.Ω U) (hu : u ≤ t.f) (hv : v ≤ t.f) (b : ↥(t.B U))
    {s : Fin m → ↥(t.B U) × ↥(t.B U)} (hs : s ∈ Count.tuples (t.couples ω b y x) t.free m) :
    (t.exits U).real {z | ∀ j, z ∈ {z | (s j).1 ∈ t.alive u z ∧ (s j).2 ∈ t.alive v z}} ≤
      (t.survival u * t.survival v)^m := by
  obtain ⟨hm,hp⟩ := Count.mem_tuples.mp hs
  let g : Fin m ⊕ Fin m → ↥(t.B U) := Sum.elim (fun j => (s j).1) fun j => (s j).2
  have hd {i j : Fin m} (h : i ≠ j) : t.free (s i) (s j) := by
    rcases lt_or_gt_of_ne h with h | h
    · exact hp i j h
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hp j i h
      exact ⟨h₁.symm,h₃.symm,h₂.symm,h₄.symm⟩
  have hself (i : Fin m) : (s i).1 ≠ (s i).2 := (mem_filter.mp (hm i)).2.1
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h
    · by_contra hne
      exact (hd fun e => hne (congrArg _ e)).1 h
    · by_cases e : i = j
      · subst e
        exact (hself i h).elim
      · exact ((hd e).2.1 h).elim
    · by_cases e : i = j
      · subst e
        exact (hself i h.symm).elim
      · exact ((hd e).2.2.1 h).elim
    · by_contra hne
      exact (hd fun e => hne (congrArg _ e)).2.2.2 h
  have h := t.family_survival hg (n := Sum.elim (fun _ => u) fun _ => v) (by
    rintro (i | i)
    · exact hu
    · exact hv)
  rw [Fintype.prod_sum_type] at h
  simp only [Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin] at h
  rw [mul_pow,← h]
  refine measureReal_mono fun z hz => ?_
  rintro (i | i)
  · exact (hz i).1
  · exact (hz i).2

/-- Many close pairs are unlikely as long as every center has few neighbors. -/
theorem pair_tail (ω : t.Ω U) (hu : u ≤ t.f) (hv : v ≤ t.f) (b : ↥(t.B U)) (hxy : x ≤ y)
    (hl : 0 < Λ) (hm : 8 * (m:ℝ) * Δ ≤ Λ) :
    (t.exits U).real {z | Λ * (1 + t.crowd u y * t.crowd v x) < ((t.pairs ω z u v b y x).card : ℝ) ∧
      ∀ c, (t.nearby ω z u c x).card ≤ Δ ∧ (t.nearby ω z v c x).card ≤ Δ} ≤ (31250/Λ)^m := by
  classical
  have hc := mul_nonneg (t.crowd_nonneg u y) (t.crowd_nonneg v x)
  have hs := (mul_pos (t.survival_pos u) (t.survival_pos v)).le
  have hk : 0 < Λ * (1 + t.crowd u y * t.crowd v x) / 2 := by positivity
  have h := Count.moment_tail (P := t.exits U) (T := t.couples ω b y x) (C := t.free)
    (A := fun p => {z | p.1 ∈ t.alive u z ∧ p.2 ∈ t.alive v z})
    (H := fun z => t.pairs ω z u v b y x) (m := m) (L := 4*Δ)
    (fun z e => by rw [t.pairs_eq,mem_filter]; rfl) hs hk
    (fun s hs => t.free_survival ω hu hv b hs)
    (G := {z | Λ * (1 + t.crowd u y * t.crowd v x) < ((t.pairs ω z u v b y x).card : ℝ) ∧
      ∀ c, (t.nearby ω z u c x).card ≤ Δ ∧ (t.nearby ω z v c x).card ≤ Δ})
    (fun z hz q hq => by
      have hn := hz.2
      refine ⟨((t.nearby ω z v q.1 x).image fun c => (q.1,c)) ∪
            ((t.nearby ω z v q.2 x).image fun c => (q.2,c)) ∪
            (((t.nearby ω z u q.1 x).image fun a => (a,q.1)) ∪
              ((t.nearby ω z u q.2 x).image fun a => (a,q.2))),?_,?_⟩
      swap
      · rintro ⟨a,c⟩ he hf
        rw [t.pairs_eq] at he
        obtain ⟨he,ha,hc⟩ := mem_filter.mp he
        obtain ⟨he,hne,hd⟩ := mem_filter.mp he
        obtain ⟨h₁,h₂⟩ := mem_product.mp he
        have hac : a ∈ t.nearby ω z u c x := mem_filter.mpr
          ⟨mem_inter.mpr ⟨(mem_filter.mp h₁).1,ha⟩,hd⟩
        have hca : c ∈ t.nearby ω z v a x := mem_filter.mpr
          ⟨mem_inter.mpr ⟨(mem_filter.mp h₂).1,hc⟩,(dist_comm _ _).trans_le hd⟩
        by_cases e₁ : a = q.1
        · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨c,e₁ ▸ hca,by rw [e₁]⟩))
        by_cases e₂ : a = q.2
        · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨c,e₂ ▸ hca,by rw [e₂]⟩))
        by_cases e₃ : c = q.1
        · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨a,e₃ ▸ hac,by rw [e₃]⟩))
        by_cases e₄ : c = q.2
        · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨a,e₄ ▸ hac,by rw [e₄]⟩))
        exact (hf ⟨e₁,e₂,e₃,e₄⟩).elim
      refine (card_union_le _ _).trans
        ((add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_)
      have h₁ := (card_image_le (s := t.nearby ω z v q.1 x) (f := fun c => (q.1,c))).trans (hn q.1).2
      have h₂ := (card_image_le (s := t.nearby ω z v q.2 x) (f := fun c => (q.2,c))).trans (hn q.2).2
      have h₃ := (card_image_le (s := t.nearby ω z u q.1 x) (f := fun a => (a,q.1))).trans (hn q.1).1
      have h₄ := (card_image_le (s := t.nearby ω z u q.2 x) (f := fun a => (a,q.2))).trans (hn q.2).1
      omega)
    (fun z hz => by
      have hz' := hz.1
      refine le_trans ?_ hz'.le
      push_cast
      linarith only [hm,mul_nonneg hl.le hc])
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ m)
  rw [div_le_div_iff₀ hk hl]
  linarith only [mul_le_mul_of_nonneg_right (t.couples_card ω u v b hxy) hl.le,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
