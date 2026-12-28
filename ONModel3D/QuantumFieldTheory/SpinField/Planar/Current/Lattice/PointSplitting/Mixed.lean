module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Word

/-!
# Uniform limits on separated compact sets

Suppose uniform convergence fails for some words. Both the positions and
the directions of the pairs range over compact sets, so a subsequence
converges and contradicts the limit along moving centers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {G : Mixed}
    {Δ : ℝ} {a : ℕ → Spacing} {n : ℕ} {l : Fin n → Slot}

/-- Follow a probe on selected indices. -/
def Probe.along (φ : ℕ → ℕ) : Probe → Probe
  | .bond i => .bond i
  | .pair ξ => .pair (ξ ∘ φ)

def along (φ : ℕ → ℕ) : Slot → Slot
  | .inl i => .inl i
  | .inr c => .inr (c.along φ)

theorem pole_along (φ : ℕ → ℕ) (k : ℕ) (l : Slot) : pole k (along φ l) = pole (φ k) l := by
  rcases l with i | (i | ξ) <;> rfl

theorem origin_along (φ : ℕ → ℕ) (b : Spacing) (k : ℕ) (l : Slot) :
    origin ν z b k (along φ l) = origin ν z b (φ k) l := by
  rcases l with i | (i | ξ) <;> rfl

theorem frozen_along (φ : ℕ → ℕ) (l : Slot) (v : Point 2) :
    frozen (along φ l) v = frozen l v := by
  rcases l with i | c <;> rfl

theorem fits_along {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {l : Slot}
    (hl : ∀ c, l = .inr c → c.Fits a) : ∀ c, along φ l = .inr c → c.Fits (a ∘ φ) := by
  rintro c hc
  rcases l with i | (i | ξ)
  · cases hc
  · obtain rfl := Sum.inr.inj hc
    trivial
  · obtain rfl := Sum.inr.inj hc
    exact ⟨(hl _ rfl).1.comp hφ, (hl _ rfl).2.comp hφ⟩

/-- Rounding to the assigned starting sites does not change the limit. -/
theorem site_limit (ha : Vanishing a) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hl : ∀ i c, l i = .inr c → c.Fits a) {x : ℕ → Config 2 n} {y : Config 2 n}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun k => position (a (φ k)) ∘ fun i => site (a (φ k)) (φ k) (l i) (x k i)) atTop
      (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have hxi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx i) j
  have hw := ((ha.add (wide_zero ha (hl i))).comp hφ)
  rw [add_zero] at hw
  refine (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hw)).mp hxi
  have hb := (a (φ k)).property
  have hb' := hb.ne'
  let o : ℝ := Sum.elim (fun _ => (0 : Point 2)) (displacement ∘ Probe.offset (φ k)) (l i) j
  have ho : |o| ≤ wide (φ k) (l i) := by
    dsimp only [o]
    rcases l i with m | (m | ξ)
    · simp
    · simp only [Sum.elim_inr, Function.comp_apply, displacement, Probe.offset, wide, Nat.cast_one]
      by_cases h : j = m
      · subst j
        simp
      · simp [Pi.single_eq_of_ne h]
    · exact (coordinate_le _ j).trans (Nat.le_ceil _)
  have hr := abs_sub_round (x k i j / (a (φ k)).val - o / 2)
  rw [Real.dist_eq]
  change |x k i j - (a (φ k)).val * (round (x k i j / (a (φ k)).val - o / 2) : ℝ)| ≤
    (a (φ k)).val + (a (φ k)).val * _
  have he : x k i j - (a (φ k)).val * (round (x k i j / (a (φ k)).val - o / 2) : ℝ) =
      (a (φ k)).val * ((x k i j / (a (φ k)).val - o / 2 -
        round (x k i j / (a (φ k)).val - o / 2)) + o / 2) := by
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos hb, ← mul_one_add]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hb.le
  rw [abs_div, abs_two]
  linarith only [hr, ho, abs_nonneg o]

/-- Every mixed limit follows from the statement for one moving pair. -/
theorem hasMixedLimit (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hB : BoundedPrediction) (hz : SpinPrediction z) (hr : Replaces ν)
    (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hG : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) : HasMixedLimit ν z G := by
  intro a ha n l hl D A hA hi
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := frequently_iff_seq_forall.mp (not_eventually.mp hn)
  push Not at hbad
  choose x hmem herr using hbad
  let w (k : ℕ) (i : Fin n) : Point 2 := pole (φ k) (l i)
  have hw (k : ℕ) : w k ∈ Metric.closedBall (0 : Fin n → Point 2) 1 := by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    dsimp only [w]
    cases l i with
    | inl m => simp [pole]
    | inr c => exact polarization_le (φ k) c j
  obtain ⟨⟨y, v⟩, ⟨hy, -⟩, ψ, hψ, hlim⟩ :=
    (hA.prod (isCompact_closedBall (0 : Fin n → Point 2) 1)).tendsto_subseq
      (x := fun k => (x k, w k)) fun k => ⟨hmem k, hw k⟩
  have hx : Tendsto (x ∘ ψ) atTop (𝓝 y) := (continuous_fst.tendsto _).comp hlim
  have hv (i : Fin n) : Tendsto (fun k => w (ψ k) i) atTop (𝓝 (v i)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) i
  have hθ := hφ.comp hψ.tendsto_atTop
  have hc := converges hν ht hB hz hr hs hG (ha.comp hθ)
    (l := fun i => along (φ ∘ ψ) (l i)) (v := v) (fun i => fits_along hθ (hl i))
    (fun i => (hv i).congr fun k => (pole_along _ _ _).symm) D _ y (hi y hy) (site_limit ha hθ hl hx)
  have hd := tendsto_derivatives hG l D (hi y hy) hx hv
  simp only [origin_along, frozen_along, one_mul] at hc
  have he := hc.sub hd
  rw [sub_self] at he
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
  refine (herr (ψ k)).not_gt ?_
  rw [dist_comm]
  convert hk using 2
  have hl' : label (φ (ψ k)) ∘ l = fun i => frozen (l i) (w (ψ k) i) :=
    funext fun i => label_eq _ _
  rw [hl']
  congr 1
  have hF : latticeCorrelation ν (observable ν z (φ (ψ k))) (a (φ (ψ k))) l =
      Transfer.productWord ν (fun i => origin ν z (a (φ (ψ k))) (φ (ψ k)) (l i)) :=
    funext fun s => word_eq ν z _ _ l s
  rw [hF]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
