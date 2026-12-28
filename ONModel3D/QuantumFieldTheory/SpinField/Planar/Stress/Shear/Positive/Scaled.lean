module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Even

/-! A scaled pair of two distinct nonzero points defines a state of
the magnetic radial Hilbert space at all sufficiently small widths.
No stress state is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


open Insertion.Radial (inner_state inv_radius inv_ne inv_injective pairing_right spin dilate_spin)

variable {p q x y : Point 2} {s t : ℝ}

def places (p q : Point 2) (h : ℝ) : Config 2 2 := ![h • p, h • q]

def scaled (K : Kernel 2) (Δ : ℝ) (p q : Point 2) (h : ℝ) : Magnetic K Δ :=
  ∑ i : Fin 2, h ^ (2 * Δ) • state (magneticExtension K) Δ ![i,i] (places p q h)

def even (K : Kernel 2) (Δ : ℝ) (p q : Point 2) (h : ℝ) : Magnetic K Δ :=
  scaled K Δ p q h + scaled K Δ (-q) (-p) h -
    (2 : ℝ) • scaled K Δ (half p q) (-(half p q)) h

theorem scaled_diameter (K : Kernel 2) (Δ : ℝ) (u : Direction) (r h : ℝ)
    (hr : 0 < r) (hh : 0 < h) :
    scaled K Δ (r • u.val) (-(r • u.val)) h =
      (r ^ (2 * Δ))⁻¹ • shellState (magneticExtension K) Δ (h * r) u.val := by
  simp only [scaled, shellState, places, endpoints, smul_neg, smul_smul, Finset.smul_sum,
    Real.mul_rpow hh.le hr.le]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, inv_mul_cancel₀ (Real.rpow_pos_of_pos hr _).ne', mul_one]

theorem eventually_good (hp : p ≠ 0) (hq : q ≠ 0) (hd : p ≠ q) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), Good (places p q h) := by
  have ht (x : Point 2) : ∀ᶠ h in 𝓝[>] (0 : ℝ), radius (h • x) < 1 := by
    have hc : Continuous fun h : ℝ => radius (h • x) :=
      continuous_radius.comp (continuous_id.smul continuous_const)
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto 0).eventually_lt_const (by norm_num [radius]))
  filter_upwards [self_mem_nhdsWithin, ht p, ht q] with h hh hp' hq'
  change 0 < h at hh
  refine ⟨injective_two ((smul_right_injective _ hh.ne').ne hd), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact smul_ne_zero hh.ne' hp
    · exact smul_ne_zero hh.ne' hq
  · intro i
    fin_cases i
    · exact hp'
    · exact hq'

theorem place_scale (Δ : ℝ) (i : Fin 2) (hh : 0 < h)
    (ha : Good (places p q h)) :
    (ha.word ![i,i]).scale Δ = h ^ (2 * Δ) * h ^ (2 * Δ) *
      (radius p ^ (2 * Δ) * radius q ^ (2 * Δ)) := by
  change (∏ j : Fin 2, radius (places p q h j) ^ (2 * Δ)) = _
  simp only [places, Fin.prod_univ_two, cons_val_zero, cons_val_one, radius_smul hh.le,
    Real.mul_rpow hh.le (show 0 ≤ radius _ from Real.sqrt_nonneg _)]
  ring

theorem inv_place (x : Point 2) (hx : x ≠ 0) (hh : 0 < h) :
    inversion (h • x) = h⁻¹ • inversion x := by
  rw [inversion, inversion, radius_smul hh.le, smul_smul, smul_smul]
  have hp := (radius_pos hx).ne'
  congr 1
  field_simp

def partner (x y : Point 2) (t : ℝ) : Config 2 2 :=
  ![t • inversion x, t • inversion y]

theorem partner_distinct (hd : x ≠ y) (ht : 0 < t) : Function.Injective (partner x y t) :=
  injective_two ((smul_right_injective _ ht.ne').ne (inv_injective.ne hd))

theorem partner_exterior (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 < radius (partner x y t i) := by
  obtain ⟨t, ht, ht'⟩ := ((eventually_gt_atTop (radius x)).and
    (eventually_gt_atTop (radius y))).exists
  have ht₀ := (radius_pos hx).trans ht
  refine ⟨t, ht₀, fun i => ?_⟩
  fin_cases i
  · change 1 < radius (t • inversion x)
    rw [radius_smul ht₀.le, inv_radius hx, ← div_eq_mul_inv]
    exact (one_lt_div (radius_pos hx)).mpr ht
  · change 1 < radius (t • inversion y)
    rw [radius_smul ht₀.le, inv_radius hy, ← div_eq_mul_inv]
    exact (one_lt_div (radius_pos hy)).mpr ht'

theorem scaled_append (hx : x ≠ 0) (hy : y ≠ 0) (hs : 0 < s) (p q : Point 2) (h t : ℝ) :
    (fun k => (t * s) • (1 : Tensor).mulVec
      (Fin.append (places p q h) (inversion ∘ places x y s) k) + 0) =
      Fin.append (places p q (t * (h * s))) (partner x y t) := by
  funext k
  cases k using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    fin_cases i <;> simp [places, smul_smul, show t * s * h = t * (h * s) by ring]
  | right i =>
    simp only [Fin.append_right]
    fin_cases i <;> simp [places, partner, inv_place x hx hs, inv_place y hy hs, smul_smul,
      hs.ne']

def partnerFactor (Δ t : ℝ) (x y : Point 2) : ℝ :=
  t ^ (2 * Δ) / (radius x ^ (2 * Δ) * radius y ^ (2 * Δ))

theorem partner_factor (hx : x ≠ 0) (hy : y ≠ 0) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (Δ : ℝ) :
    h ^ (2 * Δ) * (s ^ (2 * Δ) *
      (s ^ (2 * Δ) * s ^ (2 * Δ) * (radius x ^ (2 * Δ) * radius y ^ (2 * Δ)))⁻¹) =
    partnerFactor Δ t x y * (t * (h * s)) ^ (2 * Δ) *
      (t * s) ^ (-((2 + 2 : ℕ) : ℝ) * Δ) := by
  rw [show -((2 + 2 : ℕ) : ℝ) * Δ = -(2 * Δ + 2 * Δ) by norm_num; ring,
    Real.rpow_neg (by positivity), Real.rpow_add (by positivity),
    Real.mul_rpow ht.le hs.le, Real.mul_rpow ht.le (by positivity), Real.mul_rpow hh.le hs.le,
    partnerFactor]
  have ht' := (Real.rpow_pos_of_pos ht (2 * Δ)).ne'
  have hs' := (Real.rpow_pos_of_pos hs (2 * Δ)).ne'
  have hx' := (Real.rpow_pos_of_pos (radius_pos hx) (2 * Δ)).ne'
  have hy' := (Real.rpow_pos_of_pos (radius_pos hy) (2 * Δ)).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
