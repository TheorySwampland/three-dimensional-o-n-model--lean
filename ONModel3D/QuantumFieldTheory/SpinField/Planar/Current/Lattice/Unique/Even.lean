module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Approximant

/-!
# The symmetric cut

A function which is even under the reflection has equal left and right caps.
Between the caps the cut function is frozen on the cubes. Its gradient is a
bounded density which lives in the layer and away from the cubes.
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
variable {m : ℕ} {c : Fin m → Point 2} {ψ : RealTest} {r t B : ℝ}


theorem front_flip (hs : ∀ x, ζ (flip 0 x) = ζ x) (s : ℝ) (x : Point 2) :
    front ζ (-s) 0 (flip 0 x) = -front ζ s 0 x := by
  have h₀ : flip 0 x 0 = -x 0 := by simp [flip]
  rw [front, front, ite_eq_left rfl, ite_eq_left rfl, hs, cap, cap, h₀, inv_neg, neg_mul_neg]
  ring

/-- The caps of an even function agree. -/
theorem even_cap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Neutral K Δ D v)
    (hζ : HasCompactSupport ⇑ζ) (hs : ∀ x, ζ (flip 0 x) = ζ x) {V : Set (Point 2)} (hV : IsOpen V)
    {G : Space μ} (hG : G ∈ regionSpace (Window.regular hν hS h).products V)
    (he : mirrorSpace (Window.regular hν hS h) h.reconstruction 0 G = G) {s : ℝ} {ρ : Spacing}
    (hc : strip ζ s ⊆ clear V ρ) :
    smeared K (Window.regular hν hS h).products Δ v ρ (front ζ (-s)) G =
      smeared K (Window.regular hν hS h).products Δ v ρ (front ζ s) G := by
  obtain ⟨C, -, hf⟩ := front_density hζ
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · subst i
    rw [← integral_flip_point 0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [front_flip hs]
    by_cases hx : x ∈ strip ζ s
    · have hv := value_mirror hν hS h hD 0 0 hV hG (hc hx)
      rw [he, ite_eq_left rfl] at hv
      rw [hv]
      ring
    · rw [(hf s).support 0 x hx, neg_zero, zero_mul, zero_mul]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [front, front, ite_eq_right hi, ite_eq_right hi]

/-- The gradient between the caps. -/
@[expose] def core (ψ ζ : RealTest) (r : ℝ) (c : Fin m → Point 2) (t : ℝ) (i : Fin 3) (x : Point 2) : ℝ :=
  ramp t x * ramp (-t) x * fderiv ℝ (frozen ψ ζ r c) x (Pi.single i 1)

/-- The layer without the cubes. -/
@[expose] def room (B r t : ℝ) (c : Fin m → Point 2) : Set (Point 2) :=
  {x | ‖x‖ ≤ B ∧ |x 0| ≤ 3 * t ∧ ∀ i, 22 / 5 * r ≤ ‖x - c i‖}

theorem room_compact (B r t : ℝ) (c : Fin m → Point 2) : IsCompact (room B r t c) := by
  have hcl : IsClosed {x : Point 2 | |x 0| ≤ 3 * t ∧ ∀ i, 22 / 5 * r ≤ ‖x - c i‖} := by
    have h₁ : IsClosed {x : Point 2 | |x 0| ≤ 3 * t} :=
      isClosed_le (continuous_apply 0).abs continuous_const
    have h₂ : IsClosed {x : Point 2 | ∀ i, 22 / 5 * r ≤ ‖x - c i‖} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const
        (continuous_id.sub continuous_const).norm
    exact h₁.inter h₂
  have he : room B r t c = Metric.closedBall 0 B ∩
      {x : Point 2 | |x 0| ≤ 3 * t ∧ ∀ i, 22 / 5 * r ≤ ‖x - c i‖} := by
    ext x
    exact and_congr mem_closedBall_zero_iff.symm Iff.rfl
  rw [he]
  exact (isCompact_closedBall _ _).inter_right hcl

/-- A frozen function vanishes far away. -/
theorem frozen_support (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c) (hr : r ≤ 1)
    (hB : tsupport ⇑ζ ⊆ Metric.closedBall 0 B) :
    tsupport (frozen ψ ζ r c) ⊆ Metric.closedBall 0 (B + 5) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  by_contra hn
  rw [mem_closedBall_zero_iff, not_le] at hn
  have hz {y : Point 2} (hy : B < ‖y‖) : ζ y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    hy.not_ge (mem_closedBall_zero_iff.mp (hB h))
  refine hx ?_
  by_cases hx' : ∃ i, ‖x - c i‖ < 5 * r
  · obtain ⟨i, hi⟩ := hx'
    have h₁ := norm_sub_norm_le x (c i)
    rw [frozen_near hout hc hi, hz (by linarith only [hn]),
      hz (by linarith only [h₁, hi, hn, hr] : B < ‖c i‖), sub_zero, zero_mul, add_zero]
  · push Not at hx'
    rw [frozen_far hout hc fun i => by linarith only [hx' i, hc.positive], hz (by linarith only [hn])]

theorem core_density {κ : ℝ} (hin : ∀ x, ‖x‖ < 22 / 5 → ψ x = 1)
    (hout : ∀ x, 24 / 5 ≤ ‖x‖ → ψ x = 0) (hc : Arranged r t c) (hr : r ≤ 1) (ht : 0 < t)
    (hB : tsupport ⇑ζ ⊆ Metric.closedBall 0 B) (hκ : ∀ x, ‖fderiv ℝ (frozen ψ ζ r c) x‖ ≤ κ) :
    Density (room (B + 5) r t c) κ (core ψ ζ r c t) where
  compact := room_compact _ _ _ _
  nonneg := (norm_nonneg _).trans (hκ 0)
  continuous i := ((ramp_smooth t).continuous.mul (ramp_smooth (-t)).continuous).mul
    (((frozen_smooth ψ ζ r c).continuous_fderiv (by simp)).clm_apply continuous_const)
  support i x hx := by
    by_contra hne
    have h₁ := left_ne_zero_of_mul hne
    have h₂ : fderiv ℝ (frozen ψ ζ r c) x ≠ 0 := fun h0 => right_ne_zero_of_mul hne (by rw [h0]; rfl)
    refine hx ⟨?_, abs_le.mpr ⟨?_, ?_⟩, fun i => ?_⟩
    · exact mem_closedBall_zero_iff.mp (frozen_support hout hc hr hB
        (tsupport_fderiv_subset ℝ (subset_tsupport _ h₂)))
    · by_contra hn
      refine left_ne_zero_of_mul h₁ (rise_low ?_)
      rw [← div_eq_inv_mul, div_le_iff₀ ht]
      linarith only [hn]
    · by_contra hn
      refine right_ne_zero_of_mul h₁ (rise_low ?_)
      rw [inv_neg, neg_mul, ← div_eq_inv_mul, neg_le_neg_iff, le_div_iff₀ ht]
      linarith only [hn]
    · by_contra hn
      exact h₂ (frozen_flat hin hout hc (lt_of_not_ge hn))
  bound i x := by
    have h₁ : |ramp t x * ramp (-t) x| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (ramp_nonneg _ _) (ramp_nonneg _ _))]
      exact (mul_le_mul (ramp_le _ _) (ramp_le _ _) (ramp_nonneg _ _) one_pos.le).trans_eq (one_mul 1)
    have h₂ : |fderiv ℝ (frozen ψ ζ r c) x (Pi.single i 1)| ≤ κ := by
      refine ((fderiv ℝ (frozen ψ ζ r c) x).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hκ x
    rw [core, abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) one_pos.le).trans_eq (one_mul κ)

/-- The layer without the cubes is clear of the cubes. -/
theorem room_clear {ρ : Spacing} (hρ : ρ.val ≤ r / 5) : room B r t c ⊆ clear (blocks r c) ρ := by
  intro x hx y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  have hi' : ‖y - c i‖ < 4 * r := hi
  have h₁ : ‖y - x‖ ≤ radius (y - x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => coordinate_le (y - x) j
  have h₂ := norm_sub_norm_le (x - c i) (y - c i)
  rw [show x - c i - (y - c i) = x - y by abel, norm_sub_rev x y] at h₂
  change ρ.val < radius (y - x)
  have h₃ := hx.2.2 i
  have h₄ : 0 < ρ.val := ρ.property
  linarith only [h₁, h₂, h₃, h₄, hi', hρ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
