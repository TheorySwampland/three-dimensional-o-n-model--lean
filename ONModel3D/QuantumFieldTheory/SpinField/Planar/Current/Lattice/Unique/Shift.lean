module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Front

/-!
# Moving the left cap

The charge identity moves a cap along the first coordinate. The remaining
density is bounded and lies between the two positions, so its reading is
controlled by near orthogonality to the left half space.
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


theorem Density.combine (hk : Density T κ k) (hk' : Density T' κ' k') (a b : ℝ) :
    Density (T ∪ T') (|a| * κ + |b| * κ') fun i x => a * k i x + b * k' i x where
  compact := hk.compact.union hk'.compact
  nonneg := add_nonneg (mul_nonneg (abs_nonneg _) hk.nonneg) (mul_nonneg (abs_nonneg _) hk'.nonneg)
  continuous i := (continuous_const.mul (hk.continuous i)).add (continuous_const.mul (hk'.continuous i))
  support i x hx := by
    rw [hk.support i x fun h => hx (.inl h), hk'.support i x fun h => hx (.inr h), mul_zero,
      mul_zero, add_zero]
  bound i x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hk.bound i x) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hk'.bound i x) (abs_nonneg _))

/-- The density of the cap at scale s. A negative scale gives the right cap. -/
@[expose] def front (ζ : RealTest) (s : ℝ) (i : Fin 3) (x : Point 2) : ℝ :=
  if i = 0 then cap s x * ζ x else 0

/-- The support of the cap at scale s. -/
@[expose] def strip (ζ : RealTest) (s : ℝ) : Set (Point 2) :=
  tsupport ⇑ζ ∩ {x | -3 ≤ s⁻¹ * x 0 ∧ s⁻¹ * x 0 ≤ -2}

theorem strip_left {s : ℝ} (hs : 0 < s) {x : Point 2} (hx : x ∈ strip ζ s) : x 0 ≤ -2 * s := by
  have := hx.2.2
  rw [← div_eq_inv_mul, div_le_iff₀ hs] at this
  exact this

theorem front_density (hζ : HasCompactSupport ⇑ζ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
    Density (strip ζ s) (C * |s|⁻¹) (front ζ s) := by
  obtain ⟨C, hC, hr⟩ := exists_deriv_bound
  obtain ⟨L, hL⟩ := hζ.exists_bound_of_continuous ζ.continuous
  refine ⟨C * max L 1, mul_pos hC (lt_max_of_lt_right one_pos), fun s => ⟨?_, by positivity,
    fun i => ?_, fun i x hx => ?_, fun i x => ?_⟩⟩
  · refine hζ.isCompact.inter_right ?_
    have hc : Continuous fun x : Point 2 => s⁻¹ * x 0 := continuous_const.mul (continuous_apply 0)
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  · by_cases h : i = 0
    · rw [show front ζ s i = fun x => cap s x * ζ x from funext fun x => ite_eq_left h]
      exact (cap_continuous s).mul ζ.continuous
    · rw [show front ζ s i = fun _ => 0 from funext fun x => ite_eq_right h]
      exact continuous_const
  · by_cases h : i = 0
    · rw [front, ite_eq_left h]
      by_cases h₁ : x ∈ tsupport ⇑ζ
      · rw [cap]
        rcases lt_or_ge (s⁻¹ * x 0) (-3) with h₂ | h₂
        · rw [deriv_rise_low h₂, mul_zero, zero_mul]
        · rw [deriv_rise_high (lt_of_not_ge fun h₃ => hx ⟨h₁, h₂, h₃⟩), mul_zero, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport h₁, mul_zero]
    · rw [front, ite_eq_right h]
  · by_cases h : i = 0
    · rw [front, ite_eq_left h, cap, abs_mul, abs_mul, abs_inv]
      calc
        _ ≤ |s|⁻¹ * C * max L 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hr _) (by positivity))
          ((hL x).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [front, ite_eq_right h, abs_zero]
      positivity

/-- The charge identity moves the left cap from scale s₁ to scale s₂. -/
theorem exists_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hD : Neutral K Δ D v)
    (hζ : HasCompactSupport ⇑ζ) : ∃ C : ℝ, 0 < C ∧ ∀ (s₁ s₂ r : Spacing) (t : ℝ),
      r.val ≤ s₁.val → t ≤ s₁.val → s₁.val ≤ s₂.val → s₂.val ≤ 1 →
      ∀ G ∈ regionSpace hm {y | -t < y 0}, ∀ η : ℝ, 0 ≤ η →
      (∀ Z ∈ regionSpace hm {y | y 0 < -s₁.val}, |⟪Z,G⟫| ≤ η * (1 + ‖Z‖)) →
      |smeared K hm Δ v r (front ζ s₁.val) G - smeared K hm Δ v r (front ζ s₂.val) G| ≤
        η * (1 + C * s₁.val ^ (-(4 / 5) : ℝ) * √s₂.val) + C * s₁.val ^ 2 * ‖G‖ := by
  obtain ⟨L, hL, hgrad⟩ := exists_gradient ζ
  obtain ⟨B, hB, hball⟩ := hζ.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨C, hC, hsm⟩ := exists_small (hm := hm) hν hS h ht hD B
  obtain ⟨C₁, hC₁, hf⟩ := front_density hζ
  let E := 24 * B ^ 2
  have hE : 0 < E := by positivity
  refine ⟨C * L * (√E + E), by positivity, fun s₁ s₂ r t hr hts hs hs' G hG η hη hZ => ?_⟩
  have h₁ : 0 < s₁.val := s₁.property
  have h₂ : 0 < s₂.val := s₂.property
  let V : Set (Point 2) := {y | -t < y 0}
  have hV : IsOpen V := half_open (-t)
  let g : Point 2 → ℝ := fun x => ramp s₁.val x - ramp s₂.val x
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := (ramp_smooth _).sub (ramp_smooth _)
  have hgh {x : Point 2} (hx : -2 * s₁.val < x 0) : g x = 0 := by
    have ha {s : ℝ} (hs₀ : 0 < s) (hs : s₁.val ≤ s) : ramp s x = 1 := rise_high (by
      rw [← div_eq_inv_mul, le_div_iff₀ hs₀]
      linarith only [hx, hs])
    change ramp s₁.val x - ramp s₂.val x = 0
    rw [ha h₁ le_rfl, ha h₂ hs, sub_self]
  have hgl {x : Point 2} (hx : x 0 < -3 * s₂.val) : g x = 0 := by
    have ha {s : ℝ} (hs₀ : 0 < s) (hs : s ≤ s₂.val) : ramp s x = 0 := rise_low (by
      rw [← div_eq_inv_mul, div_le_iff₀ hs₀]
      linarith only [hx, hs])
    change ramp s₁.val x - ramp s₂.val x = 0
    rw [ha h₁ hs, ha h₂ le_rfl, sub_self]
  have hcomp : HasCompactSupport fun x => g x * ζ x := hζ.mul_left
  let ξ : RealTest := hcomp.toSchwartzMap (hgs.mul (ζ.smooth ⊤))
  have hξ : ⇑ξ = fun x => g x * ζ x := rfl
  let k : Fin 3 → Point 2 → ℝ := fun i x => g x * slope ζ i x
  let T : Set (Point 2) := tsupport ⇑ζ ∩ {x | -3 * s₂.val ≤ x 0 ∧ x 0 ≤ -2 * s₁.val}
  have hk : Density T L k := by
    refine ⟨hζ.isCompact.inter_right ((isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const)), hL.le,
      fun i => hgs.continuous.mul (slope_continuous ζ i), fun i x hx => ?_, fun i x => ?_⟩
    · by_cases hx' : slope ζ i x = 0
      · exact (congrArg (g x * ·) hx').trans (mul_zero _)
      · have hx₁ := tsupport_fderiv_subset ℝ (slope_support hx')
        have hz : g x = 0 := by
          rcases lt_or_ge (x 0) (-3 * s₂.val) with h₃ | h₃
          · exact hgl h₃
          · exact hgh (lt_of_not_ge fun h₄ => hx ⟨hx₁, h₃, h₄⟩)
        exact (congrArg (· * slope ζ i x) hz).trans (zero_mul _)
    · have hg₁ : |g x| ≤ 1 := by
        change |ramp s₁.val x - ramp s₂.val x| ≤ 1
        rw [abs_le]
        constructor <;> linarith only [ramp_nonneg s₁.val x, ramp_le s₁.val x,
          ramp_nonneg s₂.val x, ramp_le s₂.val x]
      have hsl : |slope ζ i x| ≤ L := by
        refine ((fderiv ℝ ⇑ζ x).le_opNorm _).trans ?_
        rw [Pi.norm_single, norm_one, mul_one]
        exact hgrad x
      exact (abs_mul _ _).trans_le ((mul_le_mul hg₁ hsl (abs_nonneg _) one_pos.le).trans_eq (one_mul L))
  have hT₁ : T ⊆ clear V s₁ := fun x hx => half_clear (by linarith only [hx.2.2, hts])
  have hTr : T ⊆ clear V r := fun x hx => half_clear (by linarith only [hx.2.2, hts, hr])
  have hs₁ : strip ζ s₁.val ⊆ clear V r := fun x hx =>
    half_clear (by linarith only [strip_left h₁ hx, hts, hr])
  have hs₂ : strip ζ s₂.val ⊆ clear V r := fun x hx =>
    half_clear (by linarith only [strip_left h₂ hx, hts, hr, hs])
  have hsupp : tsupport (fderiv ℝ ⇑ξ) ⊆ clear V r := by
    refine (tsupport_fderiv_subset ℝ).trans ?_
    have hle : tsupport ⇑ξ ⊆ {x : Point 2 | x 0 ≤ -2 * s₁.val} := by
      refine closure_minimal (fun x hx => ?_) (isClosed_le (continuous_apply 0) continuous_const)
      by_contra hn
      exact hx (show g x * ζ x = 0 by rw [hgh (lt_of_not_ge hn), zero_mul])
    exact fun x hx => half_clear (by linarith only [show x 0 ≤ _ from hle hx, hts, hr])
  have hzero := value_charge hν hS h hm hD hV (show HasCompactSupport ⇑ξ from hcomp) hsupp hG
  have hsl (i) (x : Point 2) : slope ξ i x =
      1 * (1 * front ζ s₁.val i x + -1 * front ζ s₂.val i x) + 1 * k i x := by
    rw [slope, hξ, slope_mul (hgs.differentiable (by simp) x)
      ((ζ.smooth 1).differentiable one_ne_zero x)]
    change fderiv ℝ (ramp s₁.val - ramp s₂.val) x (Pi.single i 1) * ζ x + k i x = _
    rw [fderiv_sub ((ramp_smooth _).differentiable (by simp) x)
      ((ramp_smooth _).differentiable (by simp) x), sub_apply, ramp_slope, ramp_slope, front, front]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      ring
    · simp only [hi, ite_false]
      ring
  have hz : smeared K hm Δ v r (fun i x =>
      1 * (1 * front ζ s₁.val i x + -1 * front ζ s₂.val i x) + 1 * k i x) G = 0 := by
    refine Eq.trans ?_ hzero
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hsl]
  rw [smeared_add hν hS h hD hV hG ((hf s₁.val).combine (hf s₂.val) 1 (-1)) hk
    (Set.union_subset hs₁ hs₂) hTr, smeared_add hν hS h hD hV hG (hf s₁.val) (hf s₂.val) hs₁ hs₂,
    one_mul, one_mul, one_mul] at hz
  have hmain := hsm s₁ (hs.trans hs') T L k (Set.inter_subset_left.trans hball) hk V hV hT₁ G hG η hη
    fun Z hZ' => hZ Z (regionSpace_mono hm (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
      have h₃ := (le_abs_self _).trans (coordinate_le (y - x) 0)
      have h₄ : radius (y - x) < s₁.val := hxy
      rw [Pi.sub_apply] at h₃
      change y 0 < -s₁.val
      linarith only [h₃, h₄, hx.2.2]) hZ')
  rw [smeared_radius hν hS h hD hV hG hk hT₁ hTr] at hmain
  have hvol : volume.real T ≤ E * s₂.val := by
    refine (slab_volume hB.le (by positivity : 0 ≤ 3 * s₂.val) fun x hx => ?_).trans_eq (by
      simp only [E]; ring)
    refine ⟨mem_closedBall_zero_iff.mp (hball hx.1), abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hx.2.1]
    · linarith only [hx.2.2, h₁, h₂]
  have hroot : √(volume.real T) ≤ √E * √s₂.val := by
    rw [← Real.sqrt_mul hE.le]
    exact Real.sqrt_le_sqrt hvol
  have hvol' : volume.real T ≤ E := hvol.trans (mul_le_of_le_one_right hE.le hs')
  rw [show smeared K hm Δ v r (front ζ s₁.val) G - smeared K hm Δ v r (front ζ s₂.val) G =
    -smeared K hm Δ v r k G by linarith only [hz], abs_neg]
  refine hmain.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hη) ?_)
  · calc
      _ ≤ C * L * s₁.val ^ (-(4 / 5) : ℝ) * (√E * √s₂.val) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ C * L * s₁.val ^ (-(4 / 5) : ℝ) * ((√E + E) * √s₂.val) := by gcongr; linarith only [hE]
      _ = _ := by ring
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ C * L * s₁.val ^ 2 * E := mul_le_mul_of_nonneg_left hvol' (by positivity)
      _ ≤ C * L * s₁.val ^ 2 * (√E + E) := by gcongr; linarith only [Real.sqrt_nonneg E]
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
