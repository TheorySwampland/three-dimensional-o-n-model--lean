module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Even

/-!
# The balance of the symmetric cut

The charge identity of an even function of the cubes, applied to the
frozen cut, expresses twice the left cap by the bounded density between
the caps.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {D : VectorKernel}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {T T' : Set (Point 2)} {κ κ' : ℝ}
    {k k' : Fin 3 → Point 2 → ℝ} {ζ : RealTest}
variable {m : ℕ} {c : Fin m → Point 2} {ψ : RealTest} {r t : ℝ}


theorem cap_zero {s : ℝ} {x : Point 2} (h : ¬(-3 ≤ s⁻¹ * x 0 ∧ s⁻¹ * x 0 ≤ -2)) : cap s x = 0 := by
  rw [cap]
  rcases lt_or_ge (s⁻¹ * x 0) (-3) with h₁ | h₁
  · rw [deriv_rise_low h₁, mul_zero]
  · rw [deriv_rise_high (lt_of_not_ge fun h₂ => h ⟨h₁, h₂⟩), mul_zero]

/-- Each cap sees only one of the two steps and none of the cubes. -/
theorem cap_product (ht : 0 < t) (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c)
    {s s' : ℝ} (hs : s = t ∧ s' = -t ∨ s = -t ∧ s' = t) (x : Point 2) :
    cap s x * ramp s' x * frozen ψ ζ r c x = cap s x * ζ x := by
  by_cases h : -3 ≤ s⁻¹ * x 0 ∧ s⁻¹ * x 0 ≤ -2
  · have hs' : s'⁻¹ * x 0 = -(s⁻¹ * x 0) := by
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [inv_neg, neg_mul]
      · rw [inv_neg, neg_mul, neg_neg]
    have h₁ : ramp s' x = 1 := rise_high (by rw [hs']; linarith only [h.2])
    have h₂ : t ≤ |x 0| := by
      have ha : |s⁻¹ * x 0| = |x 0| / t := by
        rw [abs_mul, abs_inv, show |s| = t by
          rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact abs_of_pos ht
          · rw [abs_neg, abs_of_pos ht], div_eq_inv_mul]
      have hb : 2 ≤ |x 0| / t := by
        rw [← ha, abs_of_nonpos (by linarith only [h.2])]
        linarith only [h.2]
      rw [le_div_iff₀ ht] at hb
      linarith only [hb, ht]
    rw [h₁, mul_one, frozen_outside hout hc h₂]
  · rw [cap_zero h, zero_mul, zero_mul, zero_mul]

/-- The slope of the frozen cut. -/
theorem cut_slope (ht : 0 < t) (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c)
    (i : Fin 3) (x : Point 2) :
    fderiv ℝ (fun y => ramp t y * ramp (-t) y * frozen ψ ζ r c y) x (Pi.single i 1) =
      1 * (1 * front ζ t i x + 1 * front ζ (-t) i x) + 1 * core ψ ζ r c t i x := by
  have hd (s : ℝ) : DifferentiableAt ℝ (ramp s) x := (ramp_smooth s).differentiable (by simp) x
  rw [slope_mul (a := fun y => ramp t y * ramp (-t) y) ((hd t).mul (hd (-t))) ((frozen_smooth ψ ζ r c).differentiable (by simp) x),
    slope_mul (hd t) (hd (-t)), ramp_slope, ramp_slope, front, front, core]
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    have h₁ := cap_product (ζ := ζ) ht hout hc (.inl ⟨rfl, rfl⟩) x
    have h₂ := cap_product (ζ := ζ) ht hout hc (.inr ⟨rfl, rfl⟩) x
    linear_combination h₁ + h₂
  · simp only [hi, ite_false]
    ring

/-- Twice the left cap of an even function is the reading between the caps. -/
theorem even_balance (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Neutral K Δ D v)
    (hζ : HasCompactSupport ⇑ζ) (hs : ∀ x, ζ (flip 0 x) = ζ x)
    (hin : ∀ x, ‖x‖ < 22 / 5 → ψ x = 1) (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hone : ∀ x, |ψ x| ≤ 1)
    (ht : 0 < t) (hc : Arranged r t c) (hr : r ≤ 1) {G : Space μ}
    (hG : G ∈ regionSpace (Window.regular hν hS h).products (blocks r c))
    (he : mirrorSpace (Window.regular hν hS h) h.reconstruction 0 G = G) {ρ : Spacing}
    (hρ : ρ.val ≤ r / 5) :
    2 * smeared K (Window.regular hν hS h).products Δ v ρ (front ζ t) G +
      smeared K (Window.regular hν hS h).products Δ v ρ (core ψ ζ r c t) G = 0 := by
  let hm := (Window.regular hν hS h).products
  obtain ⟨B, -, hB⟩ := hζ.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨κ, -, hκ⟩ := frozen_gradient hone hout ζ
  obtain ⟨C, -, hf⟩ := front_density hζ
  have hV := blocks_open r c
  have hk := core_density hin hout hc hr ht hB (hκ m c r t hc)
  have hroom : room (B + 5) r t c ⊆ clear (blocks r c) ρ := room_clear hρ
  have hstrip {s : ℝ} (hs : |s| = t) : strip ζ s ⊆ clear (blocks r c) ρ := by
    intro x hx y hy
    have h₀ : s ≠ 0 := fun h0 => ht.ne (by rw [← hs, h0, abs_zero])
    have h₁ : 2 * t ≤ |x 0| := by
      have ha : |x 0| = |s⁻¹ * x 0| * t := by
        rw [← hs, abs_mul, abs_inv, mul_right_comm, inv_mul_cancel₀ (abs_ne_zero.mpr h₀), one_mul]
      rw [ha, abs_of_nonpos (by linarith only [hx.2.2])]
      exact mul_le_mul_of_nonneg_right (by linarith only [hx.2.2]) ht.le
    have h₂ := coordinate_le (y - x) 0
    have h₃ := abs_sub_abs_le_abs_sub (x 0) (y 0)
    rw [Pi.sub_apply, abs_sub_comm] at h₂
    change ρ.val < radius (y - x)
    linarith only [h₁, h₂, h₃, blocks_layer hc hy, hρ, hc.positive, ht]
  have hs₁ := hstrip (abs_of_pos ht)
  have hs₂ := hstrip ((abs_neg t).trans (abs_of_pos ht))
  let q : Point 2 → ℝ := fun y => ramp t y * ramp (-t) y * frozen ψ ζ r c y
  have hq : HasCompactSupport q := HasCompactSupport.mul_left
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (frozen_support hout hc hr hB))
  let ξ : RealTest := hq.toSchwartzMap
    (((ramp_smooth t).mul (ramp_smooth (-t))).mul (frozen_smooth ψ ζ r c))
  have hsl (i) (x) : slope ξ i x =
      1 * (1 * front ζ t i x + 1 * front ζ (-t) i x) + 1 * core ψ ζ r c t i x :=
    cut_slope ht hout hc i x
  have hsupp : tsupport (fderiv ℝ ⇑ξ) ⊆ clear (blocks r c) ρ := by
    have hcl : IsClosed (strip ζ t ∪ strip ζ (-t) ∪ room (B + 5) r t c) :=
      (((hf t).compact.union (hf (-t)).compact).union hk.compact).isClosed
    refine (closure_minimal (fun x hx => ?_) hcl).trans
      (Set.union_subset (Set.union_subset hs₁ hs₂) hroom)
    by_contra hn
    simp only [Set.mem_union, not_or] at hn
    refine hx ?_
    have hz (i : Fin 3) : fderiv ℝ ⇑ξ x (Pi.single i 1) = 0 := by
      have h₁ := hsl i x
      rw [(hf t).support i x hn.1.1, (hf (-t)).support i x hn.1.2, hk.support i x hn.2] at h₁
      simpa using! h₁
    apply ContinuousLinearMap.ext
    intro e
    rw [← Finset.univ_sum_single e, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (Pi.single i (e i) : Point 2) = e i • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, hz, smul_zero]
  have hzero := value_charge hν hS h hm hD hV (show HasCompactSupport ⇑ξ from hq) hsupp hG
  have hsum : smeared K hm Δ v ρ (fun i x =>
      1 * (1 * front ζ t i x + 1 * front ζ (-t) i x) + 1 * core ψ ζ r c t i x) G = 0 := by
    refine Eq.trans ?_ hzero
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hsl]
  rw [smeared_add hν hS h hD hV hG ((hf t).combine (hf (-t)) 1 1) hk
    (Set.union_subset hs₁ hs₂) hroom, smeared_add hν hS h hD hV hG (hf t) (hf (-t)) hs₁ hs₂,
    even_cap hν hS h hD hζ hs hV hG he hs₁] at hsum
  linarith only [hsum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
