module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Near
public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Random.Threshold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The local increments of a monotone function of the random set are increments
under a shift of one parameter. Their sum over all sites is bounded by the total
variation, continuity/scalar-variance/mass.md, after (12). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random

open Finset MeasureTheory

variable {J M n k : ℕ} {j : Fin (J + 1)} {T ω : ℝ} {x : Site} {W : Finset Site → ℝ}

/-- The shift for the slope `k` at the scale `j`. -/
def stride (j k : ℕ) : ℝ := 352 * (k:ℝ) * 2 ^ j

theorem stride_nonneg (j k : ℕ) : 0 ≤ stride j k := by unfold stride; positivity

/-- The increment of `W` when one parameter moves in both directions. -/
def swell (n : ℕ) (W : Finset Site → ℝ) (j k : ℕ) (a : Label J M)
    (p : ℝ × (Label J M → ℝ)) : ℝ :=
  W (carve n p.1 (p.2 + Pi.single a (stride j k))) -
    W (carve n p.1 (p.2 - Pi.single a (stride j k)))

/-- The mean increment over the threshold and the parameters. -/
def meanSwell (n : ℕ) (W : Finset Site → ℝ) (j k : ℕ) (a : Label J M) : ℝ :=
  ∫ p, swell n W j k a p
    ∂(volume.restrict (Set.Ioc ((n:ℝ) / 3) (2 * n / 3))).prod (noise width)

/-- A function of the set which increases between the two extreme sets. -/
def IsIncreasing (M n : ℕ) (W : Finset Site → ℝ) : Prop :=
  ∀ S S', inner M n ⊆ S → S ⊆ S' → S' ⊆ outer M → W S ≤ W S'

theorem measurable_swell (a : Label J M) : Measurable (swell n W j k a) :=
  ((measurable_carve W).comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
    ((measurable_carve W).comp (measurable_fst.prodMk (measurable_snd.sub_const _)))

theorem abs_carve_le (n : ℕ) (W : Finset Site → ℝ) (z : ℝ) (ξ : Label J M → ℝ) :
    |W (carve n z ξ)| ≤ ∑ S ∈ (box M).powerset, |W S| := abs_reading_le W (z, ξ)

theorem abs_swell_le (a : Label J M) (p : ℝ × (Label J M → ℝ)) : |swell n W j k a p| ≤
    ∑ S ∈ (box M).powerset, |W S| + ∑ S ∈ (box M).powerset, |W S| := by
  rw [swell]
  exact (abs_sub _ _).trans (add_le_add (abs_carve_le n W _ _) (abs_carve_le n W _ _))

theorem integrable_swell (a : Label J M) : Integrable (swell n W j k a)
    ((volume.restrict (Set.Ioc ((n:ℝ) / 3) (2 * n / 3))).prod (noise width)) :=
  integrable_of_bounded (measurable_swell a) (abs_swell_le a)

theorem carve_single_subset (a : Label J M) {h : ℝ} (hh : 0 ≤ h) (z : ℝ) (ξ : Label J M → ℝ) :
    carve n z (ξ - Pi.single a h) ⊆ carve n z (ξ + Pi.single a h) :=
  carve_mono ((sub_le_self _ (single_nonneg a hh)).trans
    (le_add_of_nonneg_right (single_nonneg a hh)))

section Monotone

variable (hW : IsIncreasing M n W)
include hW

theorem swell_nonneg (a : Label J M) (p : ℝ × (Label J M → ℝ)) : 0 ≤ swell n W j k a p :=
  sub_nonneg.mpr (hW _ _ inner_subset_carve
    (carve_single_subset a (stride_nonneg j k) _ _) carve_subset_outer)

theorem meanSwell_nonneg (a : Label J M) : 0 ≤ meanSwell n W j k a :=
  integral_nonneg fun p => swell_nonneg hW a p

/-- The sum over the parameters of one scale. -/
theorem sum_meanSwell_le (hω : W (outer M) - W (inner M n) ≤ ω) (j : Fin (J + 1)) (k : ℕ) :
    ∑ a ∈ tier (M := M) j, meanSwell n W j k a ≤
      704 * k * 2 ^ (j : ℕ) * Real.exp (1056 * k) * ω := by
  have hn : (n:ℝ) / 3 ≤ 2 * n / 3 := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith only [this]
  have h := sum_shift_two_le (Φ := fun z (ξ : Label J M → ℝ) => W (carve n z ξ)) (s := width)
    (A := tier j) (σ := 2 ^ (j : ℕ)) (m := W (inner M n)) (ω := ω) width_pos
    (fun a ha => by rw [width, mem_tier.mp ha]) (measurable_carve W)
    (fun z ξ ζ hle => hW _ _ inner_subset_carve (carve_mono hle) carve_subset_outer)
    (fun z ξ => hW _ _ subset_rfl inner_subset_carve carve_subset_outer)
    (fun z ξ => (hW _ _ inner_subset_carve carve_subset_outer subset_rfl).trans
      (by linarith only [hω]))
    (fun z t ξ ht => hW _ _ inner_subset_carve (carve_raise ht) carve_subset_outer)
    hn (stride_nonneg j k)
  refine le_trans (Finset.sum_le_sum fun a _ => le_of_eq ?_) (h.trans_eq ?_)
  · rw [meanSwell, integral_prod _ (integrable_swell a), intervalIntegral.integral_of_le hn]
    rfl
  · have h1 : 3 * stride j k / 2 ^ (j : ℕ) = 1056 * k := by
      unfold stride
      field_simp
      ring
    rw [h1, stride]
    ring

open scoped Classical in
/-- The weighted increment at one site. -/
theorem integral_increment_le (hroom : HasRoom J n T) (hx : x ∈ box (2 * M)) :
    ∫ p, (if IsNear (carve n p.1 p.2) x (2 * 2 ^ (j : ℕ)) then
      Real.exp (-1200 * steep p.2 x (2 * 2 ^ (j : ℕ) + 1)) *
        √(W (carve n p.1 p.2 ∪ cell x (2 * 2 ^ (j : ℕ))) -
          W (carve n p.1 p.2 \ cell x (2 * 2 ^ (j : ℕ)))) ^ 2 else 0) ∂joint J M n T ≤
      ∑ k ∈ Icc 1 (⌈T⌉₊ + 1), Real.exp (-1200 * k) * meanSwell n W j k (key j x hx) := by
  let a := key j x hx
  let s (p : ℝ × (Label J M → ℝ)) : ℝ :=
    ∑ k ∈ Icc 1 (⌈T⌉₊ + 1), Real.exp (-1200 * k) * swell n W j k a p
  have hs0 (p : ℝ × (Label J M → ℝ)) (k : ℕ) : 0 ≤ Real.exp (-1200 * k) * swell n W j k a p :=
    mul_nonneg (Real.exp_nonneg _) (swell_nonneg hW a p)
  have hi (k : ℕ) := (integrable_swell (n := n) (W := W) (j := j) (k := k) a).const_mul
    (Real.exp (-1200 * k))
  have his : Integrable s
      ((volume.restrict (Set.Ioc ((n:ℝ) / 3) (2 * n / 3))).prod (noise width)) :=
    integrable_finsetSum _ fun k _ => hi k
  have hle : joint J M n T ≤
      (volume.restrict (Set.Ioc ((n:ℝ) / 3) (2 * n / 3))).prod (noise width) :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  refine (integral_mono_of_nonneg (ae_of_all _ fun p => ?_) (his.mono_measure hle) ?_).trans
    ((integral_mono_measure hle (ae_of_all _ fun p => Finset.sum_nonneg fun k _ => hs0 p k)
      his).trans_eq ?_)
  · dsimp only [Pi.zero_apply]
    split_ifs
    exacts [by positivity, le_rfl]
  · filter_upwards [ae_joint J M n T] with p hp
    by_cases h : IsNear (carve n p.1 p.2) x (2 * 2 ^ (j : ℕ))
    · rw [ite_eq_left h]
      let κ := steep p.2 x (2 * 2 ^ (j : ℕ) + 1)
      obtain ⟨h1, h2⟩ := carve_key hroom hp.2 hp.1 hx h
      have h3 : √(W (carve n p.1 p.2 ∪ cell x (2 * 2 ^ (j : ℕ))) -
          W (carve n p.1 p.2 \ cell x (2 * 2 ^ (j : ℕ)))) ^ 2 ≤ swell n W j κ a p := by
        have h4 : W (carve n p.1 p.2 ∪ cell x (2 * 2 ^ (j : ℕ))) -
            W (carve n p.1 p.2 \ cell x (2 * 2 ^ (j : ℕ))) ≤ swell n W j κ a p :=
          sub_le_sub (hW _ _ (inner_subset_carve.trans Finset.subset_union_left) h1
            carve_subset_outer) (hW _ _ inner_subset_carve h2
              (Finset.sdiff_subset.trans carve_subset_outer))
        by_cases h5 : 0 ≤ W (carve n p.1 p.2 ∪ cell x (2 * 2 ^ (j : ℕ))) -
            W (carve n p.1 p.2 \ cell x (2 * 2 ^ (j : ℕ)))
        · rwa [Real.sq_sqrt h5]
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h5), sq, mul_zero]
          exact swell_nonneg hW a p
      exact (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)).trans
        (Finset.single_le_sum (f := fun k : ℕ => Real.exp (-1200 * k) * swell n W j k a p)
          (fun k _ => hs0 p k) (Finset.mem_Icc.mpr
            ⟨one_le_steep _ _ _, steep_le hroom.1 hp.2 x _⟩))
    · rw [ite_eq_right h]
      exact Finset.sum_nonneg fun k _ => hs0 p k
  · rw [integral_finsetSum _ fun k _ => hi k]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

end Monotone

/-- Each parameter serves a bounded number of sites. -/
theorem sum_key_le (g : Label J M → ℝ) (hg : ∀ a, 0 ≤ g a) (j : Fin (J + 1)) :
    ∑ x : ↥(box (2 * M)), g (key j x.val x.property) ≤
      ((2 * mesh j : ℕ) : ℝ) ^ 3 * ∑ a ∈ tier j, g a := by
  classical
  have hm : ∀ x ∈ (univ : Finset ↥(box (2 * M))), key j x.val x.property ∈ tier (M := M) j :=
    fun x _ => mem_tier.mpr rfl
  rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_congr rfl fun x hx => congrArg g (Finset.mem_filter.mp hx).2, Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg a)
  have h : (univ.filter fun x : ↥(box (2 * M)) => key j x.val x.property = a).card ≤
      ((box (2 * M)).filter fun x => pick j x = a.2.val).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    have h1 := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨x.property, by rw [← h1]; rfl⟩
  exact_mod_cast h.trans (card_pick_le _ j a.2.val)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut.Random
end
