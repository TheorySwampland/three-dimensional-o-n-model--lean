module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines

/-!
# The pair away from the spins

If every spin is many lengths away from the center, the pair is read by
its prediction in a box of the size of the gap. This gives the exponent
two at the pair and the magnetic exponent at each spin, including close
spins.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Contact (gap gap_le gap_le_one gap_pos gap_nonneg le_gap exponent position_dist)
open Insertion (closeSet)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C γ : ℝ} {G : Mixed} {n : ℕ}

theorem half_norm (a : Spacing) (ξ : Site) : ‖half a ξ‖ ≤ a.val * reach ξ / 2 := by
  have ha : 0 < a.val := a.property
  have hd : ‖displacement ξ‖ ≤ reach ξ :=
    (Insertion.radius_ge _).trans (radius_le_reach ξ)
  rw [half, norm_smul, Real.norm_of_nonneg (half_pos ha).le]
  have := mul_le_mul_of_nonneg_left hd (half_pos ha).le
  linarith

/-- The assigned site of the pair is within one length of its center. -/
theorem place_zero (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (l : Fin n → Fin 2)
    (x : Config 2 (n + 1)) :
    ‖position a (place a k ξ l x 0) - x 0‖ ≤ a.val / 2 + a.val * reach (ξ k) / 2 := by
  have h := start_near a k ξ (x 0)
  have he : position a (place a k ξ l x 0) - x 0 =
      (position a (place a k ξ l x 0) - (x 0 - half a (ξ k))) - half a (ξ k) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add h (half_norm a (ξ k)))

theorem place_succ (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (l : Fin n → Fin 2)
    (x : Config 2 (n + 1)) (j : Fin n) :
    ‖position a (place a k ξ l x j.succ) - x j.succ‖ ≤ a.val / 2 :=
  spin_near a k (l j) (x j.succ)

/-- Distances of the assigned sites, with the rounding errors. -/
theorem site_dist {a : Spacing} {p q : Site} {x y : Point 2} {s t : ℝ}
    (hp : ‖position a p - x‖ ≤ s) (hq : ‖position a q - y‖ ≤ t) :
    ‖x - y‖ - s - t ≤ a.val * dist p q := by
  have he : x - y = (position a p - position a q) - (position a p - x) + (position a q - y) := by
    abel
  have h₁ : ‖x - y‖ ≤ ‖position a p - position a q‖ + ‖position a p - x‖ +
      ‖position a q - y‖ := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith [position_dist a p q]

/-- The word as an insertion of the pair at the origin. -/
theorem correlation_insert (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (a : Spacing) (k : ℕ) (ξ : ℕ → Site) (l : Fin n → Fin 2)
    (p : Fin (n + 1) → Site) :
    latticeCorrelation ν (observable ν z k) a (slots ξ l) p =
      a.val⁻¹ ^ 2 * ∫ σ, pair ν (ξ k) 0 (QFTInfra.Lattice.MaximalCorrelation.translate (p 0) σ) *
        ∏ i, ((z a).val * (σ (p i.succ)).val (l i)) ∂ν.toMeasure := by
  rw [latticeCorrelation, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hs (i : Fin n) : observable ν z k a (slots ξ l i.succ) (p i.succ) σ =
      (z a).val * (σ (p i.succ)).val (l i) := by
    simp [observable, slots, spinValue, Pi.single_apply]
  have hp : observable ν z k a (slots ξ l 0) (p 0) σ = a.val⁻¹ ^ 2 * pair ν (ξ k) (p 0) σ := rfl
  dsimp only
  rw [Fin.prod_univ_succ, hp, pair_translate, mul_assoc]
  simp only [hs]

private theorem radii (hγ : 0 ≤ γ) {a : ℝ} {x : Config 2 (n + 1)}
    (hx : Function.Injective x) {r : Fin (n + 1) → ℝ} (hr : ∀ i, gap x i / 2 ≤ a + r i) :
    ∏ i, (a + r i) ^ (-exponent γ n i) ≤ 2 ^ (∑ i, exponent γ n i) * Contact.weight (exponent γ n) x := by
  have h₀ (i : Fin (n + 1)) : 0 ≤ exponent γ n i := by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [exponent, hγ]
  have hg (i : Fin (n + 1)) := gap_pos hx i
  rw [Real.rpow_sum_of_pos two_pos, Contact.weight, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ =>
    Real.rpow_nonneg ((half_pos (hg i)).le.trans (hr i)) _) fun i _ => ?_
  refine (Real.rpow_le_rpow_of_nonpos (half_pos (hg i)) (hr i)
    (neg_nonpos.mpr (h₀ i))).trans_eq ?_
  rw [Real.div_rpow (hg i).le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]

/-- Configurations without a spin near the pair have the weight of one bond. -/
theorem far_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hB : SpinPairMeasurement ν K Δ C B G) (hr : Replaces ν) (hγ : Δ < γ) (hγ' : γ < 3 / 2)
    (n : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∃ N : ℕ, ∀ᶠ a : Spacing in atBot, ∀ (k : ℕ) (ξ : ℕ → Site),
      N ≤ reach (ξ k) → 640 * (a.val * reach (ξ k)) ≤ 1 →
      ∀ (l : Fin n → Fin 2) (x : Config 2 (n + 1)), Function.Injective x →
        Fin.tail x ∉ closeSet 640 (a.val * reach (ξ k)) (x 0) →
        |latticeCorrelation ν (observable ν z k) a (slots ξ l) (place a k ξ l x)| ≤
          E * Contact.weight (exponent γ n) x := by
  have hγ₀ : 0 ≤ γ := by linarith [h.lower]
  have hb : BoundedPrediction := (Gap.Screen.Period.boundedMirror hν ht).predictions hν ht
  obtain ⟨A, hA, N, hN⟩ := pair_decay hν hS h ht hB hr hb
  obtain ⟨D, hD, hd⟩ := Bound.insertion_bound hν hS h ht hγ hγ' n
  have hT : (0 : ℝ) < 2 ^ (∑ i, exponent γ n i) := Real.rpow_pos_of_pos two_pos _
  refine ⟨D * A * 2 ^ (∑ i, exponent γ n i), by positivity, max N 1, ?_⟩
  filter_upwards [hd] with a ha k ξ hξ hu l x hx hf
  let m := reach (ξ k)
  have hm : 1 ≤ m := (le_max_right N 1).trans hξ
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha₀ : 0 < a.val := a.property
  let R : ℝ := a.val * m
  have hR : 0 < R := mul_pos ha₀ (zero_lt_one.trans_le hm')
  have haR : a.val ≤ R := le_mul_of_one_le_right ha₀.le hm'
  have hu' : 640 * R ≤ 1 := hu
  have far (j : Fin n) : 320 * R ≤ ‖x j.succ - x 0‖ := by
    have h₁ : ¬radius (Fin.tail x j - x 0) < 640 * R := fun h => hf ⟨j, h⟩
    have h₂ := Multiple.radius_le_norm (Fin.tail x j - x 0)
    change _ ≤ ‖Fin.tail x j - x 0‖
    linarith [not_lt.mp h₁]
  have hg₀ : 320 * R ≤ gap x 0 := le_gap (by linarith) fun j hj => by
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
    rw [norm_sub_rev]
    exact far i
  let r : Fin (n + 1) → ℝ := Fin.cons (gap x 0 / 2) fun j => max 0 (gap x j.succ / 2 - a.val)
  have hg (i : Fin (n + 1)) := gap_le_one x i
  have hg' (i : Fin (n + 1)) := gap_nonneg x i
  have hr₀ : ∀ i, 0 ≤ r i := Fin.cases (half_pos (gap_pos hx 0)).le fun j => le_max_left _ _
  have hr₁ : ∀ i, r i ≤ 1 := Fin.cases (by simp only [r, Fin.cons_zero]; linarith [hg 0])
    fun j => max_le zero_le_one (by linarith [hg j.succ])
  have hzero := place_zero a k ξ l x
  have hhalf (j : Fin n) : ‖x j.succ - x 0‖ / 2 ≤
      a.val * dist (place a k ξ l x j.succ) (place a k ξ l x 0) := by
    have h₁ := site_dist (place_succ a k ξ l x j) hzero
    have h₂ := far j
    change ‖x j.succ - x 0‖ - a.val / 2 - (a.val / 2 + R / 2) ≤ _ at h₁
    linarith
  have hsep : ∀ i j, i ≠ j →
      r i ≤ a.val * dist (place a k ξ l x i) (place a k ξ l x j) := by
    refine Fin.cases ?_ fun i => ?_
    · refine Fin.cases (fun h => (h rfl).elim) fun j _ => ?_
      have h₁ := gap_le x (i := 0) (j := j.succ) (Fin.succ_ne_zero j)
      rw [norm_sub_rev] at h₁
      rw [dist_comm]
      simp only [r, Fin.cons_zero]
      linarith [hhalf j]
    · refine Fin.cases (fun _ => ?_) fun j hij => ?_
      · have h₁ := gap_le x (i := i.succ) (j := 0) (Fin.succ_ne_zero i).symm
        refine max_le (mul_nonneg ha₀.le dist_nonneg) ?_
        linarith [hhalf i]
      · have h₁ := gap_le x (i := i.succ) (j := j.succ) hij.symm
        have h₂ := site_dist (place_succ a k ξ l x i) (place_succ a k ξ l x j)
        refine max_le (mul_nonneg ha₀.le dist_nonneg) ?_
        linarith [hg' i.succ]
  have hbox : DependsOn (pair ν (ξ k) 0) (box (2 * m) : Set Site) :=
    (pair_local ν (ξ k)).mono (Finset.coe_subset.mpr
      (Cut.box_subset (by omega)))
  have hw := ha (pair ν (ξ k) 0) (2 * m) A (pair_bounded ν (ξ k)) hbox (by omega) hA.le
    (hN (ξ k) ((le_max_left N 1).trans hξ)) l (place a k ξ l x) r hr₀ hr₁ hsep (by
      simp only [r, Fin.cons_zero]
      push_cast
      have : a.val * (m : ℝ) = R := rfl
      nlinarith)
  rw [correlation_insert]
  refine hw.trans ?_
  have hp := radii (a := a.val) hγ₀ hx (r := r) (Fin.cases (by
    simp only [r, Fin.cons_zero]
    linarith) fun j => by
      simp only [r, Fin.cons_succ]
      linarith [le_max_right 0 (gap x j.succ / 2 - a.val)])
  calc
    _ ≤ D * A * (2 ^ (∑ i, exponent γ n i) * Contact.weight (exponent γ n) x) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
