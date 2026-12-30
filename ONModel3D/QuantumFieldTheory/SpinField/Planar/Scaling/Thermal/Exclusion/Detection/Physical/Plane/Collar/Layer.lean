module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Rectangle.Corner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball

/-! Discretize nested neighborhoods of an arbitrary compact set.
At fixed positive separation, a common lattice scale controls both
the number and the size of the cubes in the covering argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar

open Filter StatisticalMechanics QFTInfra.Foundation Critical Metric
open Recovery (location)
open Recovery.Block
open scoped Topology

variable {K : Set (Point 2)} (hK : IsCompact K) {s v : ℝ} {a : ℕ → Spacing}

def band (s : ℝ) (b : Spacing) : Finset Site :=
  ((Current.Lattice.Identify.location_finite (hK.cthickening (r := s)) b).subset
    (Set.preimage_mono (thickening_subset_cthickening s K))).toFinset

@[simp] theorem mem_band {b : Spacing} {x : Site} :
    x ∈ band hK s b ↔ location b x ∈ thickening s K := Set.Finite.mem_toFinset _

theorem coe_band (b : Spacing) (s : ℝ) :
    (band hK s b : Set Site) = location b ⁻¹' thickening s K :=
  Set.ext fun _ => mem_band hK

theorem band_mono (b : Spacing) (hs : s ≤ v) : band hK s b ⊆ band hK v b :=
  fun _ hx => (mem_band hK).mpr (thickening_mono hs K ((mem_band hK).mp hx))

def frame (s : ℝ) (b : Spacing) : Finset Site := neighborhood (band hK s b) \ band hK s b

theorem frame_disjoint (b : Spacing) (hs : s ≤ v) : Disjoint (frame hK v b) (band hK s b) :=
  Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (band_mono hK b hs hy)

theorem adjacent (ha : Vanishing a) (hs : s < v) :
    ∀ᶠ n in atTop, neighborhood (band hK s (a n)) ⊆ band hK v (a n) := by
  filter_upwards [(show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).eventually_le_const
    (sub_pos.mpr hs)] with n hn x hx
  obtain ⟨y,hy,hd⟩ := Compact.Cut.near hx
  obtain ⟨p,hp,ht⟩ := mem_thickening_iff.mp ((mem_band hK).mp hy)
  have he : dist (location (a n) x) (location (a n) y) ≤ v-s := by
    rw [Unit.distance,← dist_eq_norm]
    exact (mul_le_of_le_one_right (a n).property.le hd).trans hn
  exact (mem_band hK).mpr (mem_thickening_iff.mpr
    ⟨_,hp,(dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt he ht).trans_eq (by ring))⟩)

theorem scale (ha : Vanishing a) (hs : s < v) :
    ∃ M : ℕ, ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ n in atTop,
      1 ≤ r n ∧ Recovery.Layer.radius (a n) ≤ M * r n ∧
      band hK s (a n) ⊆ move 0 (box ((M+2)*r n)) ∧
      ∀ x ∈ band hK s (a n), move x (box (3*r n)) ⊆ band hK v (a n) := by
  obtain ⟨C,hC⟩ := (hK.cthickening (r := s)).isBounded.exists_norm_le
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨q,hq,hq',hq''⟩ := ((eventually_ge_atTop 1).and
    ((ht.eventually_ge_atTop C).and ((ht.const_mul_atTop (sub_pos.mpr hs)).eventually_ge_atTop
      32))).exists
  have hr := Unit.diverges ha hq
  let M := (q+1)*(2*q)
  refine ⟨M,_,hr,?_⟩
  filter_upwards [hr.eventually_ge_atTop 1,
    (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from ha).eventually_le_const zero_lt_one]
    with n hn ha'
  let r := Recovery.Layer.radius (a n) / q
  have he := Unit.cover hq hn
  have he' : (q+1)*Recovery.Layer.radius (a n) ≤ M*r :=
    (Nat.mul_le_mul_left (q+1) he).trans_eq (Nat.mul_assoc ..).symm
  refine ⟨hn,(Nat.le_mul_of_pos_left _ (Nat.succ_pos q)).trans he',?_,?_⟩
  · intro x hx
    have hc := (hC _ (thickening_subset_cthickening s K ((mem_band hK).mp hx))).trans hq'
    have hb : q*Recovery.Layer.radius (a n) ≤ (M+2)*r :=
      ((Nat.mul_le_mul_right _ (Nat.le_succ q)).trans he').trans (Nat.mul_le_mul_right _ (by omega))
    refine Cover.mem_cube.mpr fun j => ?_
    have hv := Unit.point ha' (x := x j) ((norm_le_pi_norm (location (a n) x) j).trans hc)
    rw [Pi.zero_apply]
    change 0 - ((M+2)*r : ℕ) ≤ x j ∧ x j ≤ 0 + ((M+2)*r : ℕ)
    omega
  intro x hx y hy
  obtain ⟨p,hp,ht⟩ := mem_thickening_iff.mp ((mem_band hK).mp hx)
  have hu := Stiffness.Walk.mem_ball.mp hy
  have hv : dist (location (a n) y) (location (a n) x) ≤ v-s := by
    rw [Unit.distance,← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left hu (a n).property.le).trans ?_
    push_cast
    have hw := Unit.clearance ha' hq hq''
    linarith only [hw,show 0 ≤ (a n).val*(Recovery.Layer.radius (a n)/q : ℕ) by
      exact mul_nonneg (a n).property.le (Nat.cast_nonneg _)]
  exact (mem_band hK).mpr (mem_thickening_iff.mpr
    ⟨_,hp,(dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hv ht).trans_eq (by ring))⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Collar
end
