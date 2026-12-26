module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Grid

/-! The remaining absolute weights after selecting the signed labels. The grid indices have already been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample

open Finset

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

variable {Z : Finset (Tag f n → Mark)} {V : Tag f n → Mark → ℝ}

open Box (pack packed code extras envelope)

structure Residue (A : Layout B f) (K W : ℕ) (b : ℝ) (r : Fin n → Fin B)
    (ξ : Tag f n → Site) (D : Finset (Tag f n))
    (Z : Finset (Tag f n → Mark)) (V : Tag f n → Mark → ℝ) : Prop where
  domain : Z ⊆ sample (pinned A K W r ξ) D
  support : ∀ z ∈ Z, ∀ a ∈ D, V a (z a) ≠ 0 → (pack A.p W a (z a)).2 ∈ extras A K a
  price : ∀ z ∈ Z, ∀ a ∈ D, |V a (z a)| ≤ envelope A b r a (pack A.p W a (z a)).2

theorem plain (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (ξ : Tag f n → Site) (D : Finset (Tag f n)) :
    Residue A K W b r ξ D (sample (pinned A K W r ξ) D) (A.coeff r) :=
  ⟨subset_rfl, fun _ hz a ha hn =>
    (mem_product.1 (Box.pack_mem h hW ((mem_sample.1 (pinned_mem.1 hz).1).1 a ha) hn)).2,
    fun _ _ a _ => Box.coeff_le h r a _⟩

def choices (A : Layout B f) (K : ℕ) (ξ : Tag f n → Site) (a : Tag f n) :=
  ({ξ a} : Finset Site) ×ˢ extras A K a

theorem Residue.code (h : Residue A K W b r ξ D Z V) (hz : z ∈ Z)
    (he : ∏ a ∈ D, V a (z a) ≠ 0) : Box.code A.p W D z ∈ sample (choices A K ξ) D := by
  refine mem_sample.2 ⟨fun a ha => ?_,fun _ hi => ite_eq_right hi⟩
  rw [Box.code,paste,ite_eq_left ha]
  exact mem_product.2 ⟨mem_singleton.2 ((pinned_mem.1 (h.domain hz)).2 a ha),
    h.support z hz a ha (fun e => he (prod_eq_zero ha e))⟩

theorem Residue.weight (h : Residue A K W b r ξ D Z V) (hz : z ∈ Z)
    {u : Tag f n → Mark} (hu : Box.code A.p W D z = u) :
    |∏ a ∈ D, V a (z a)| ≤ ∏ a ∈ D, envelope A b r a (u a).2 := by
  rw [abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a ha => ?_
  rw [← packed hu ha]
  exact h.price z hz a ha

def amount (A : Layout B f) (K W : ℕ) (b : ℝ) (r : Fin n → Fin B) (a : Tag f n) :=
  (∑ y ∈ extras A K a, envelope A b r a y) *
    if a ∈ Box.shifted f n then Mixed.volume W else 1

theorem amount_nonneg (hb : 0 ≤ b) (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B) (a : Tag f n) :
    0 ≤ amount A K W b r a := by
  refine mul_nonneg (sum_nonneg fun _ _ => Box.envelope_nonneg _ hb _ _ _) ?_
  split
  · exact Box.volume_nonneg W
  · exact zero_le_one

theorem Residue.collect (h : Residue A K W b r ξ D Z V) (hb : 0 ≤ b)
    (F : (Tag f n → Mark) → ℝ) {P : ℝ}
    (hc : ∀ u, ∀ Y ⊆ Z, Box.Fiber A K W r D u Y →
      (∀ z ∈ Y, (∏ a ∈ D, V a (z a)) ≠ 0) →
      ∑ z ∈ Y, |F z| ≤ P * Mixed.volume W ^ #(D ∩ Box.shifted f n)) :
    |∑ z ∈ Z, (∏ a ∈ D, V a (z a)) * F z| ≤ (∏ a ∈ D, amount A K W b r a) * P := by
  let w := fun z : Tag f n → Mark => ∏ a ∈ D, V a (z a)
  let T := Z.filter fun z => w z ≠ 0
  have hx : ∀ z ∈ T, Box.code A.p W D z ∈ sample (choices A K ξ) D := fun z hz =>
    h.code (mem_filter.1 hz).1 (mem_filter.1 hz).2
  have hs : ∑ z ∈ T, w z * F z = ∑ z ∈ Z, w z * F z := by
    refine sum_subset (filter_subset _ _) fun z hz hn => ?_
    rw [show w z = 0 from by_contra fun hn' => hn (mem_filter.2 ⟨hz,hn'⟩), zero_mul]
  have hp : ∏ a ∈ D, amount A K W b r a =
      (∑ u ∈ sample (choices A K ξ) D, ∏ a ∈ D, envelope A b r a (u a).2) *
        Mixed.volume W ^ #(D ∩ Box.shifted f n) := by
    rw [Box.sample_product _ _ (fun a (m : Mark) => envelope A b r a m.2),
      ← Box.marked_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ => by simp only [amount, choices, sum_product, sum_singleton]
  rw [← hs,← sum_fiberwise_of_maps_to hx,hp,mul_right_comm, mul_assoc,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  let Y := T.filter fun z => Box.code A.p W D z = u
  have hY : Y ⊆ Z := (filter_subset _ _).trans (filter_subset _ _)
  have hf : Box.Fiber A K W r D u Y := ⟨fun _ hz => (pinned_mem.1 (h.domain (hY hz))).1,
    fun _ hz => (mem_filter.1 hz).2⟩
  have hn : ∀ z ∈ Y, w z ≠ 0 := fun _ hz => (mem_filter.1 (mem_filter.1 hz).1).2
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (hc u Y hY hf hn) (prod_nonneg fun _ _ => Box.envelope_nonneg _ hb _ _ _)))
  rw [mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.weight (hY hz) (hf.fixed _ hz)) (abs_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample
end
