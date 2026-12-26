module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Moment

/-! The mass of an arm and of a crossed mark is finite for overlapping windows. Both lattice sums are bounded by moments of the time in the windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ a b : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}

/-- A lattice form with bounded values gives a bound for the mass of two marks. -/
theorem double_bound (hv : Tendsto v U atTop) (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2)
    (K : ∀ (Λ : Finset Site) (_ : ℕ), ↥Λ → ↥Λ → ℝ) (hK : ∀ Λ n x y, 0 ≤ K Λ n x y) {I : (Point 2 → ℝ) → (Point 2 → ℝ) → ℝ}
    (hI : ∀ π φ δ, Spread r π → Spread r φ → Far δ π φ → 0 < δ → double π φ H = ENNReal.ofReal (I π φ) ∧ 0 ≤ I π φ ∧
      ∃ Λ₀ : ι → Finset Site, ∀ Λ : ι → Finset Site, (∀ᶠ i in U, Λ₀ i ⊆ Λ i) →
        Tendsto (fun i => kernelSum (Λ i) (v i) (K (Λ i) (v i)) π φ) U (𝓝 (I π φ)))
    (hπ : Spread r π) (hφ : Spread r φ) {C : ℝ}
    (hC : ∀ᶠ i in U, ∀ᶠ Λ in atTop, kernelSum Λ (v i) (K Λ (v i)) π φ ≤ C) : double π φ H ≤ ENNReal.ofReal C := by
  obtain ⟨L,hL⟩ := exists_nat_ge r
  refine cells_fatou hπ hφ hL hH fun j => ?_
  have hp (p : {p : Site × Site // p ∈ pairs L j}) := hI (cut j π p.1.1) (cut j φ p.1.2) (1/2^j) (cut_spread hπ j _)
    (cut_spread hφ j _) (cut_far (Finset.mem_filter.mp p.2).2) (by positivity)
  choose h₁ h₂ Λ₀ h₃ using hp
  obtain ⟨Ω,hΩ⟩ := common_boxes (U := U) hv Λ₀
  obtain ⟨Ω',hΩ'⟩ := one_box hv hC
  let Λ : ι → Finset Site := fun i => Ω i ∪ Ω' i
  have h₄ : Tendsto (fun i => ∑ p : {p : Site × Site // p ∈ pairs L j}, kernelSum (Λ i) (v i) (K (Λ i) (v i))
      (cut j π p.1.1) (cut j φ p.1.2)) U (𝓝 (∑ p : {p : Site × Site // p ∈ pairs L j}, I (cut j π p.1.1) (cut j φ p.1.2))) :=
    tendsto_finsetSum _ fun p _ => h₃ p Λ ((hΩ p).mono fun i hi => hi.trans Finset.subset_union_left)
  have h₅ : ∑ p : {p : Site × Site // p ∈ pairs L j}, I (cut j π p.1.1) (cut j φ p.1.2) ≤ C := by
    refine le_of_tendsto h₄ (hΩ'.mono fun i hi => ?_)
    rw [Finset.sum_coe_sort (pairs L j) fun p => kernelSum (Λ i) (v i) (K (Λ i) (v i)) (cut j π p.1) (cut j φ p.2)]
    exact (kernel_pairs (hK _ _) hπ hφ hL _ (Finset.filter_subset _ _)).trans (hi _ Finset.subset_union_right)
  rw [← Finset.sum_coe_sort (pairs L j) fun p => double (cut j π p.1) (cut j φ p.2) H,Finset.sum_congr rfl fun p _ => h₁ p,
    ← ENNReal.ofReal_sum_of_nonneg fun p _ => h₂ p]
  exact ENNReal.ofReal_le_ofReal h₅

/-- The kernel of a crossed mark. -/
def crossKernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Point 2 → ℝ) (Λ : Finset Site) (n : ℕ) (x y : ↥Λ) : ℝ :=
  1/(markUnit ν n*markUnit ν n)*weigh (inside Λ (leg ν n b)) fun c => weigh (inside Λ (leg ν n b)) fun c' =>
    walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,y),(y,c')]

theorem cross_kernel_eq (Λ : Finset Site) (n : ℕ) : crossSum Λ ν n π b φ b = kernelSum Λ n (crossKernel ν b Λ n) π φ := by
  rw [crossSum,kernelSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  rw [weigh_swap,weigh,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  change π (point n x.val)/markUnit ν n*(φ (point n y.val)/markUnit ν n*_) = _
  rw [crossKernel]
  ring

theorem cross_time (hν : IsFreeBoundaryState betaChi ν) (hπ : Spread r π) (hφ : Spread r φ) (hb : Leg t b) (Λ : Finset Site) (n : ℕ) :
    crossSum Λ ν n π b φ b ≤ powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) (inside Λ (mark ν n π)) 1 2 +
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν n b)) (inside Λ (mark ν n φ)) 1 2 := by
  obtain ⟨M,L,hB⟩ := hb.bump
  have hU := markUnit_pos hν n
  have h₀ {ψ : Point 2 → ℝ} (hψ : Spread r ψ) : 0 ≤ inside Λ (mark ν n ψ) := fun x => div_nonneg (hψ.nonneg _) hU.le
  have h₁ : 0 ≤ inside Λ (leg ν n b) := fun x => leg_nonneg hν hB x.val
  refine (cross_spend (h₀ hπ) h₁ (h₀ hφ)).trans ?_
  have hi (f : (↥Λ → ℝ) → ℝ) (hf : Continuous f) := Marks.ensemble_integrable (freeGraph betaChi_pos.le Λ) h₁ 1 hf
  have hc (ψ : ↥Λ → ℝ) := Marks.dose_cont ψ 1
  have i₁ : Integrable (fun ρ => dose (inside Λ (mark ν n π)) 1 ρ^2) (ensemble (freeGraph betaChi_pos.le Λ)
    (inside Λ (leg ν n b)) 1) := hi _ ((hc _).pow 2)
  have i₂ : Integrable (fun ρ => dose (inside Λ (mark ν n φ)) 1 ρ^2) (ensemble (freeGraph betaChi_pos.le Λ)
    (inside Λ (leg ν n b)) 1) := hi _ ((hc _).pow 2)
  rw [powerTime,powerTime,← integral_add i₁ i₂]
  refine integral_mono (hi _ ((hc _).mul (hc _))) (i₁.add i₂) fun ρ => ?_
  simp only
  nlinarith only [sq_nonneg (dose (inside Λ (mark ν n π)) 1 ρ-dose (inside Λ (mark ν n φ)) 1 ρ),
    sq_nonneg (dose (inside Λ (mark ν n π)) 1 ρ),sq_nonneg (dose (inside Λ (mark ν n φ)) 1 ρ)]

variable (W : World ν η U v)
include W

/-- Every moment of the time in a window is bounded along the common scale. -/
theorem time_bound {c : Point 2 → ℝ} (hc : ∃ (M : ℝ) (L : ℕ), Bump c M L) (hφ : ∃ (M : ℝ) (L : ℕ), Bump φ M L) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, ∀ᶠ Λ in atTop,
      powerTime (freeGraph betaChi_pos.le Λ) (inside Λ (leg ν (v i) c)) (inside Λ (mark ν (v i) φ)) 1 m ≤ C := by
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L,hB⟩ := hc
  obtain ⟨M',L',hB'⟩ := hφ
  obtain ⟨C,hC,h⟩ := mark_time_on W.joint.free hscope W.pos W.small (hB.enlarge le_rfl (le_max_left L L'))
    (hB'.enlarge le_rfl (le_max_right L L')) m
  exact ⟨C,hC,((W.joint.grows.eventually h).and hindex).mono fun i hi => hi.1 hi.2⟩

/-- The mass of a crossed mark is finite for overlapping windows. -/
theorem cross_finite (hπ : Spread r π) (hφ : Spread r φ) (hb : Leg t b) (hr : r < t) :
    double π φ ((limitField ν U v t).n b b) ≠ ⊤ := by
  have hν := W.joint.free
  obtain ⟨C₁,_,h₁⟩ := time_bound W hb.bump hπ.bump 2
  obtain ⟨C₂,_,h₂⟩ := time_bound W hb.bump hφ.bump 2
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (double_bound W.joint.grows (r := r) (field_n_measurable W hb hb) (crossKernel ν b)
    (fun Λ n x y => mul_nonneg (by have := markUnit_pos hν n; positivity) (by
      obtain ⟨M,L,hB⟩ := hb.bump
      exact weigh_nonneg (fun c => leg_nonneg hν hB c.val) fun c => weigh_nonneg (fun c => leg_nonneg hν hB c.val) fun c' =>
        walk_nonneg ..)) (I := fun π φ => ∫ X, π X*((∫ y, φ y*crossValue ν U v b b X y)/4))
    (fun π φ δ hπ hφ hf hδ => ?_) hπ hφ (C := C₁+C₂) ?_)
  · have hm (X : Point 2) (hX : π X ≠ 0) := (cross_mass W hb hb (hφ.around hf hX) hr hδ ((hπ.inside X hX).trans_lt hr)).1
    have hn (X : Point 2) (hX : π X ≠ 0) := cross_mass_nonneg W hb hb (hφ.around hf hX) hr hδ ((hπ.inside X hX).trans_lt hr)
    refine ⟨?_,integral_nonneg fun X => ?_,?_⟩
    · rw [double]
      have hi : Integrable fun X => π X*((∫ y, φ y*crossValue ν U v b b X y)/4) := by
        by_cases h₀ : π = 0
        · simp [h₀]
        have C := cast hπ h₀ hφ hφ hb hb hf hf hr hδ
        refine (C.product fun X hX => (continuousAt_seq fun Y hY => (cross_mass W hb hb (C.mark_closed hX 0) hr hδ
          ((C.closed hX).trans_lt hr)).2 Y hY).div_const 4).integrable_of_hasCompactSupport
            (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
        by_contra hn
        exact hX (mem_closedBall_zero_iff.mpr (hπ.inside X (left_ne_zero_of_mul hn)))
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun X => ?_)]
      · refine lintegral_congr fun X => ?_
        by_cases hX : π X = 0
        · simp [hX]
        · rw [hm X hX,ENNReal.ofReal_mul (hπ.nonneg X)]
      · by_cases hX : π X = 0
        · simp [hX]
        · exact mul_nonneg (hπ.nonneg X) (div_nonneg (hn X hX) (by norm_num))
    · by_cases hX : π X = 0
      · simp [hX]
      · exact mul_nonneg (hπ.nonneg X) (div_nonneg (hn X hX) (by norm_num))
    · obtain ⟨Λ₀,h⟩ := cross_limits W hπ hφ hf hb hb hr hδ
      exact ⟨Λ₀,fun Λ hΛ => (h Λ hΛ).congr fun i => cross_kernel_eq (Λ i) (v i)⟩
  · filter_upwards [h₁,h₂] with i h₁ h₂
    filter_upwards [h₁,h₂] with Λ h₁ h₂
    rw [← cross_kernel_eq]
    exact (cross_time hν hπ hφ hb Λ (v i)).trans (add_le_add h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
