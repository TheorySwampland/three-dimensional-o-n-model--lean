module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Infinity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior windows under a dilation

Moving the exterior magnets away from the origin contracts the radial
vector of every window by the radial flow.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress (magneticExtension)
open Stress.Shear.Positive (Magnetic outside outside_eq)
open Stress.Insertion.Radial (external UnitRadius flow flow_symm flow_vector orbit scaled energy
  BoundedOrbit)
open Stress.Shear.Net.Window (radial Exterior mass exterior_inner)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image placeTest_compact
  placeTest_support)
open Stress.Fusion.Infinity (inversion_smul)
open scoped Topology RealInnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {n : ℕ} {a : Block} {s : Spacing}

theorem flow_outside (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (ht : UnitRadius t) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : y ∈ Outer n) :
    flow (magneticExtension K) Δ t (outside K Δ l y) =
      (t ^ (-Δ)) ^ n • outside K Δ l (t⁻¹ • y) := by
  have hi (i : Fin n) : inversion ((t⁻¹ • y) i) = t • inversion (y i) := by
    rw [Pi.smul_apply, inversion_smul (inv_pos.mpr ht.1), inv_inv]
  have hs : inversion ∘ (t⁻¹ • y) = t • (inversion ∘ y) := funext hi
  have hp : ∏ i, radius (inversion ((t⁻¹ • y) i)) ^ (2 * Δ) =
      (t ^ (2 * Δ)) ^ n * ∏ i, radius (inversion (y i)) ^ (2 * Δ) := by
    simp only [hi, radius_smul ht.1.le]
    rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Real.mul_rpow ht.1.le (Real.sqrt_nonneg _)
  rw [outside_eq _ _ _ hy.1 hy.2, map_smul, flow_vector hc hb ht, outside, hp, hs, smul_smul]
  change (∏ i, radius (inversion (y i)) ^ (2 * Δ)) • ((t ^ Δ) ^ n •
    Stress.Insertion.Radial.state (magneticExtension K) Δ l (t • (inversion ∘ y))) = _
  rw [smul_smul]
  congr 1
  have he : (t ^ (-Δ)) ^ n * (t ^ (2 * Δ)) ^ n = (t ^ Δ) ^ n := by
    rw [← mul_pow, ← Real.rpow_add ht.1]
    congr 2
    ring
  rw [← mul_assoc, he, mul_comm]

theorem integral_config (F : Config 2 n → ℝ) (r : Spacing) :
    (∫ y, F y) = r.val ^ (3 * n) * ∫ y : Config 2 n, F (r.val • y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hd : Module.finrank ℝ (Config 2 n) = 3 * n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3 * n
    rw [Module.finrank_pi_fintype]
    simp [Point, Nat.mul_comm]
  have hr : r.val ≠ 0 := ne_of_gt r.property
  rw [Measure.integral_comp_smul_of_nonneg volume F r.val (hR := le_of_lt r.property), hd,
    smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ hr)]

theorem mass_place (a : Block) (Δ : ℝ) (s : Spacing) (y : Config 2 a.n) :
    mass (a.place Δ s 0).f (s.val • y) = (s.val ^ (Δ - 3)) ^ a.n * mass a.f y := by
  change ∏ i, placeTest Δ s 0 (a.f i) (s.val • y i) = _
  have h (i : Fin a.n) : placeTest Δ s 0 (a.f i) (s.val • y i) = s.val ^ (Δ - 3) * a.f i (y i) := by
    rw [← placeTest_image Δ s 0, add_zero]
  simp only [h, Finset.prod_mul_distrib, Fin.prod_const]
  rfl

theorem exterior_place (ha : Exterior a) (Δ : ℝ) (hs : 1 ≤ s.val) : Exterior (a.place Δ s 0) := by
  have hi : Function.Injective fun y : Point 2 => s.val • y + 0 := fun y y' h =>
    smul_right_injective _ (ne_of_gt s.property) (add_right_cancel h)
  refine ⟨fun i => placeTest_compact _ _ _ (ha.compact i), fun i y hy => ?_, fun i j hij => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := placeTest_support Δ s 0 (ha.compact i) hy
    have h := ha.outer i u hu
    change 1 < radius (s.val • u + 0)
    rw [add_zero, radius_smul (le_of_lt s.property)]
    exact one_lt_mul_of_le_of_lt hs h
  · exact Disjoint.mono (placeTest_support Δ s 0 (ha.compact i))
      (placeTest_support Δ s 0 (ha.compact j))
      (Set.disjoint_image_of_injective hi (ha.separate hij))

theorem exterior_outer (ha : Exterior a) {y : Config 2 a.n} (hy : mass a.f y ≠ 0) :
    y ∈ Outer a.n := by
  have h (i) : y i ∈ tsupport ⇑(a.f i) :=
    subset_tsupport _ (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))
  refine ⟨fun i j hij => ?_, fun i => ha.outer i _ (h i)⟩
  by_contra hn
  exact Set.disjoint_left.mp (ha.separate hn) (h i) (hij ▸ h j)

/-- The contracted radial vector is that of the windows moved outwards. -/
theorem radial_place (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ) (ha : Exterior a) {r : Spacing}
    (hr : r.val ≤ 1) (hs : s.val = r.val⁻¹) :
    radial K Δ ((a.place Δ s 0).invert Δ) =
      flow (magneticExtension K) Δ r.val (radial K Δ (a.invert Δ)) := by
  have hr₀ : 0 < r.val := r.property
  have ht : UnitRadius r.val := ⟨hr₀, hr⟩
  have hs₁ : 1 ≤ s.val := by
    rw [hs]
    exact (one_le_inv₀ hr₀).mpr hr
  refine ext_inner_left ℝ fun V => ?_
  rw [exterior_inner hc V (exterior_place ha Δ hs₁), ← flow_symm hc hb ht, exterior_inner hc _ ha]
  refine (integral_config (n := a.n) _ s).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [mass_place]
  by_cases hy : mass a.f y = 0
  · simp [hy]
  rw [flow_symm hc hb ht, flow_outside hc hb ht a.l (exterior_outer ha hy), real_inner_smul_right,
    ← hs]
  have he : s.val ^ (3 * a.n) * (s.val ^ (Δ - 3)) ^ a.n = (r.val ^ (-Δ)) ^ a.n := by
    have hs₀ : 0 < s.val := s.property
    rw [pow_mul, ← mul_pow, ← Real.rpow_natCast s.val 3, ← Real.rpow_add hs₀, hs,
      Real.inv_rpow hr₀.le, Real.rpow_neg hr₀.le]
    congr 3
    push_cast
    ring
  rw [← he]
  change s.val ^ (3 * a.n) * ((s.val ^ (Δ - 3)) ^ a.n * mass a.f y * ⟪V, outside K Δ a.l (s.val • y)⟫) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
