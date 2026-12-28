module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Displace
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current

/-!
# Oriented blocks under axial swaps and a translated reflection

The two sites of an oriented bond exchange roles under longitudinal reflection.
The incoming and outgoing terms at one center therefore exchange with a common
minus sign. Swapping the bond direction with coordinate zero then gives the
longitudinal block in the smallness hypothesis.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

namespace Approximation

open Construction.Displacement

section

open QFTInfra.LatticeMaximalCorrelation
  (axisReflection signedPermutation signedPermutation_isometry Normal)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {s R : ℕ}

def turn (i : Fin 3) : Site → Site := signedPermutation (Equiv.swap 0 i) (fun _ => 1)

def reflect (R : ℕ) : Site → Site := axisReflection 2 (2*R)

/-- Shift along the bond direction to separate the axial projections of the tents. -/
def offset (s : ℕ) (i : Fin 3) : Site := Pi.single i (128*(s:ℤ))

theorem turn_apply (i : Fin 3) (x : Site) (j : Fin 3) :
    turn i x j = x (Equiv.swap 0 i j) := one_mul _

@[simp] theorem turn_zero (i : Fin 3) : turn i 0 = 0 := by
  funext j
  simp [turn_apply]

theorem turn_isometry (i : Fin 3) : Isometry (turn i) :=
  signedPermutation_isometry _ _ fun _ => Or.inl rfl

theorem turn_surjective (i : Fin 3) : Function.Surjective (turn i) := by
  intro x
  refine ⟨turn i x, ?_⟩
  funext j
  rw [turn_apply, turn_apply, Equiv.swap_apply_self]

theorem reflect_isometry (R : ℕ) : Isometry (reflect R) := by
  rw [reflect, ← Normal.axis_mirror]
  exact Normal.mirror_isometry _ _

theorem reflect_surjective (R : ℕ) : Function.Surjective (reflect R) := by
  rw [reflect, ← Normal.axis_mirror]
  exact (Normal.mirror_involutive _ _).surjective

theorem offset_mem (s : ℕ) (i : Fin 3) : offset s i ∈ box (128*s) := by
  rw [box_mem_iff]
  intro j
  by_cases he : j = i
  · rw [he, offset, Pi.single_eq_same]
    omega
  rw [offset, Pi.single_eq_of_ne he]
  omega

theorem center_mem (i : Fin 3) (h : 128*s ≤ R) :
    turn i (reflect R (offset s i)) ∈ box (3*R) := by
  rw [box_mem_iff]
  intro j
  rw [turn_apply, reflect, axisReflection]
  have ht := coord_le (offset_mem s i) (Equiv.swap 0 i j)
  by_cases he : Equiv.swap 0 i j = 2
  · rw [he, Function.update_self]
    rw [he] at ht
    omega
  rw [Function.update_of_ne he]
  omega

theorem center_separated (i : Fin 3) (h : 128*s ≤ R) :
    128*(s:ℤ) ≤ turn i (reflect R (offset s i)) 0 - (0 : Site) 0 := by
  rw [turn_apply, Equiv.swap_apply_left, Pi.zero_apply, sub_zero, reflect, axisReflection]
  by_cases he : i = 2
  · rw [he, Function.update_self, offset, Pi.single_eq_same]
    omega
  rw [Function.update_of_ne he, offset, Pi.single_eq_same]

end

section

open Stiffness
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped InnerProductSpace

private def flux (a b : Spin 2) : ℝ := betaChi * ⟪Current.generator a.val, b.val⟫_ℝ

private theorem flux_swap (a b : Spin 2) : flux a b = -flux b a := by
  have hj : Current.generator.adjoint = -Current.generator := by
    rw [Flow.generator_eq]
    exact Stiffness.Ward.basicRotation_skew _ _
  rw [flux, flux, Isotropy.skew_swap hj, mul_neg]

theorem double_apply (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    double i x σ =
      Current.bond betaChi i (x - Pi.single i 1) σ + Current.bond betaChi i x σ := by
  change (Flow.atom i ∘ shift (x - Pi.single i 1)) σ + (Flow.atom i ∘ shift x) σ = _
  rw [Flow.atom_shift, Flow.atom_shift]

private theorem double_flux (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    double i x σ = flux (σ (x - step i)) (σ x) + flux (σ x) (σ (x + step i)) := by
  rw [double_apply, Current.bond, Current.bond, Stiffness.current, Stiffness.current, sub_add_cancel]
  rfl

private theorem turn_step (i : Fin 3) (x : Site) :
    turn i (x - step i) = turn i x - step 0 ∧
    turn i (x + step i) = turn i x + step 0 := by
  have ht (j : Fin 3) : step i (Equiv.swap 0 i j) = step 0 j := by
    by_cases he : j = 0
    · rw [he, Equiv.swap_apply_left, step_self, step_self]
    have hne : Equiv.swap 0 i j ≠ i := fun h =>
      he ((Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left _ _).symm))
    rw [step_other hne.symm, step_other (Ne.symm he)]
  constructor <;> funext j <;>
    simp only [turn_apply, Pi.sub_apply, Pi.add_apply, ht]

theorem double_turn (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    double i x (σ ∘ turn i) = double 0 (turn i x) σ := by
  simp only [double_flux, Function.comp_apply, (turn_step i x).1, (turn_step i x).2]

def orientation (i : Fin 3) : ℝ := if i = 2 then -1 else 1

theorem orientation_abs (i : Fin 3) : |orientation i| = 1 := by
  unfold orientation
  split <;> norm_num

theorem double_reflect (R : ℕ) (i : Fin 3) (x : Site) (σ : SpinConfiguration 2) :
    double i x (σ ∘ reflect R) = orientation i * double i (reflect R x) σ := by
  simp only [double_flux, Function.comp_apply]
  by_cases he : i = 2
  · subst i
    have hl : reflect R (x - step 2) = reflect R x + step 2 := by
      funext j
      by_cases hj : j = 2
      · simp [reflect, axisReflection, hj]
        ring
      simp [reflect, axisReflection, Function.update_of_ne hj, step_other (Ne.symm hj)]
    have hr : reflect R (x + step 2) = reflect R x - step 2 := by
      funext j
      by_cases hj : j = 2
      · simp [reflect, axisReflection, hj]
        ring
      simp [reflect, axisReflection, Function.update_of_ne hj, step_other (Ne.symm hj)]
    rw [hl, hr, flux_swap (σ (reflect R x + step 2)), flux_swap (σ (reflect R x))
      (σ (reflect R x - step 2)), orientation, ite_eq_left rfl]
    ring
  have hl : reflect R (x - step i) = reflect R x - step i := by
    funext j
    by_cases hj : j = 2
    · simp [reflect, axisReflection, hj, step_other he]
    simp [reflect, axisReflection, Function.update_of_ne hj]
  have hr : reflect R (x + step i) = reflect R x + step i := by
    funext j
    by_cases hj : j = 2
    · simp [reflect, axisReflection, hj, step_other he]
    simp [reflect, axisReflection, Function.update_of_ne hj]
  rw [hl, hr, orientation, ite_eq_right he, one_mul]

end

/-! Transport the two finite sums to the full test cube. -/

open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R s : ℕ} {u : Site}

/-- An onto isometry transports a centered tent and its full finite sum. -/
theorem transport (i : Fin 3) (hR : 0 < R) (hs : s ≤ R)
    {f : Site → Site} {c : ℝ} (hf : Isometry f) (hon : Function.Surjective f)
    (hu : f u ∈ box (3*R))
    (ht : ∀ x σ, double i x (σ ∘ f) = c * double 0 (f x) σ)
    (σ : SpinConfiguration 2) :
    lump s i u (σ ∘ f) = c * ((R:ℝ) * Block R (tent s (f u)) σ) := by
  let p (x : Site) := f (u + x)
  have hd (x) : dist (p x) (f u) = dist x 0 := by
    rw [show p x = f (u+x) from rfl, hf.dist_eq, dist_eq_norm, dist_zero_right,
      add_sub_cancel_left]
  have hi : Function.Injective p := fun _ _ h => add_left_cancel (hf.injective h)
  have hm (y : Site) : y ∈ (box s).image p ↔ y - f u ∈ box s := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_box_norm, ← dist_eq_norm, hd, dist_zero_right, ← mem_box_norm]
    intro hy
    obtain ⟨z,rfl⟩ := hon y
    have he : p (z - u) = f z := by simp [p]
    refine ⟨z - u, ?_, he⟩
    rw [mem_box_norm, ← dist_zero_right (z-u), ← hd, he, dist_eq_norm]
    exact mem_box_norm.mp hy
  have hb : (box s).image p ⊆ box (4*R) := by
    intro y hy
    have he := add_mem ((hm y).mp hy) hu
    rw [sub_add_cancel] at he
    exact mem_box_norm.mpr ((mem_box_norm.mp he).trans (Nat.cast_le.mpr (by omega)))
  have hsum : (∑ y ∈ (box s).image p, tent s (f u) y * double 0 y σ) =
      ∑ y ∈ box (4*R), tent s (f u) y * double 0 y σ := by
    refine Finset.sum_subset hb fun y _ hy => ?_
    rw [tent_zero (mt (hm y).mpr hy), zero_mul]
  rw [Finset.sum_image hi.injOn] at hsum
  rw [Block, mul_div_cancel₀ _ (Nat.cast_pos.mpr hR).ne']
  simp only [← double_apply, lump, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ht, tent, tent, hd]
  change _ * (c * double 0 (p x) σ) = _
  ring

theorem mixed_eq (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    (hs : 0 < s) (hR : 1040*s ≤ R) :
    |mixed ν R (lump s i 0) (lump s i (offset s i))| =
      (R:ℝ)^2 * |∫ σ, Block R (tent s 0) σ *
        Block R (tent s (turn i (reflect R (offset s i)))) σ ∂ν.toMeasure| := by
  have ht : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ turn i)
      ν.toMeasure ν.toMeasure :=
    (Threshold.reflected hν).1.cubic (Equiv.swap 0 i) (fun _ => 1) (fun _ => Or.inl rfl)
  have hr : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ reflect R)
      ν.toMeasure ν.toMeasure := by
    simpa only [reflect, Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving (Threshold.reflected hν).1 (2*R)
  have hm := Transfer.invariant ht
    ((lump_box hν i hs hR (origin_mem (128*s))).measurable.mul
      ((lump_box hν i hs hR (offset_mem s i)).measurable.comp hr.measurable))
  have hp : 0 < R := by omega
  have h₀ (σ : SpinConfiguration 2) :
      lump s i 0 (σ ∘ turn i) = R * Block R (tent s 0) σ := by
    have h := transport (u := 0) (s := s) i hp (by omega)
      (turn_isometry i) (turn_surjective i) (by rw [turn_zero]; exact origin_mem _)
      (c := 1) (fun x σ => by rw [double_turn, one_mul]) σ
    simpa only [turn_zero,one_mul] using h
  have h₁ (σ : SpinConfiguration 2) : lump s i (offset s i) ((σ ∘ turn i) ∘ reflect R) =
      orientation i * ((R:ℝ) * Block R (tent s (turn i (reflect R (offset s i)))) σ) := by
    refine transport i hp (by omega) ((turn_isometry i).comp (reflect_isometry R))
      ((turn_surjective i).comp (reflect_surjective R)) (center_mem i (by omega)) ?_ σ
    intro x τ
    change double i x ((τ ∘ turn i) ∘ reflect R) = _
    simp only [Function.comp_apply, double_reflect, double_turn]
  have he : mixed ν R (lump s i 0) (lump s i (offset s i)) =
      (orientation i * (R:ℝ)^2) * (∫ σ, Block R (tent s 0) σ *
        Block R (tent s (turn i (reflect R (offset s i)))) σ ∂ν.toMeasure) := by
    refine hm.symm.trans ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with σ
    change lump s i 0 (σ ∘ turn i) * lump s i (offset s i) ((σ ∘ turn i) ∘ reflect R) = _
    rw [h₀, h₁]
    ring
  rw [he, abs_mul, abs_mul, orientation_abs, one_mul, abs_of_nonneg (sq_nonneg _)]

end Approximation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
