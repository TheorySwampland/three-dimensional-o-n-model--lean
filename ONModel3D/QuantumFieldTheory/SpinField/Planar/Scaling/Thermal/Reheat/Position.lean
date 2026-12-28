module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import Mathlib.Analysis.SpecificLimits.Basic

/-! Read the entire positive axis of a window realization at
arbitrary real meshes. All the estimates on two radii are taken at
one fixed temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band)
open QFTInfra.Foundation

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {η c C r : ℝ}

/-- Integer representative of a physical separation on a real mesh. -/
def distance (a : Spacing) (r : ℝ) : ℕ := ⌊r * a.val⁻¹⌋₊

def observation (b : Band) (a z : Spacing) (r : ℝ) : ℝ :=
  z.val ^ 2 * axial (XY.freeState b) (distance a r)

theorem distance_limit (ha : Vanishing a) (hr : 0 < r) :
    Tendsto (fun i => (a i).val * distance (a i) r) atTop (𝓝 r) := by
  have ht : Tendsto (fun i => (a i).val⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ha, Eventually.of_forall fun j => (a j).property⟩)
  refine ((tendsto_nat_floor_mul_div_atTop hr.le).comp ht).congr fun i => ?_
  rw [Function.comp_apply, div_inv_eq_mul, mul_comm]
  rfl

theorem distance_radius (a : Spacing) (hr : 0 < r) (ha : (zoomMesh _ hr a).val ≤ 1) :
    distance a r = meshRadius (zoomMesh _ hr a) := by
  rw [meshRadius_eq_floor ha]
  simp only [distance, zoomMesh, Dilation.mesh, mul_inv, inv_inv]

theorem distance_top (ha : Vanishing a) (hr : 0 < r) :
    Tendsto (fun i => distance (a i) r) atTop atTop := by
  have ht := zoomMesh_vanishing ha hr
  refine (meshRadius_tendsto ht).congr' ?_
  exact (Tendsto.eventually_le_const zero_lt_one ht).mono fun _ hi =>
    (distance_radius _ hr hi).symm

theorem Realization.axis (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun i => observation (b i) (a i) (z i) r) atTop (𝓝 (profile P r)) := by
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hx : (Pi.single 0 r : Point 2) ≠ 0 := fun he =>
    hr.ne' (by simpa using congrFun he 0)
  exact (moving_limit hS h.fine hD (hb b a z P h) h.field hx
    (position_axis (y := fun i => distance (a i) r) (distance_limit h.fine hr))).1

theorem Realization.profile_one (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) : profile P 1 = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.axis hS hg hη hc zero_lt_one) h.unit ?_
  filter_upwards [Tendsto.eventually_le_const zero_lt_one h.fine] with i hi
  simp only [observation, distance, one_mul, meshRadius_eq_floor hi]

/-- Both comparison exponents pass to all physical distances. In
particular no field in the compact family loses positivity at a new
magnification. -/
theorem Realization.strict (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) :
    Strict (profile P) η := by
  obtain ⟨n, d, D, _, hd, hD, hax⟩ := hg.axial_bounds hη hc hC
  have hb (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
      d * (y / x) ^ (1 + η) * profile P y ≤ profile P x ∧
      profile P x ≤ D * (y / x) ^ (3 / 2 - η) * profile P y := by
    have hy := hx.trans_le hxy
    let t (i : ℕ) := (distance (a i) y : ℝ) / distance (a i) x
    let f (i) := observation (b i) (a i) (z i)
    have ht : Tendsto t atTop (𝓝 (y / x)) := by
      refine ((distance_limit h.fine hy).div (distance_limit h.fine hx) hx.ne').congr ?_
      exact fun i => mul_div_mul_left _ _ (a i).property.ne'
    have hm := h.mass.const_mul y
    rw [mul_zero] at hm
    have he : ∀ᶠ i in atTop, d * t i ^ (1+η) * f i y ≤ f i x ∧
        f i x ≤ D * t i ^ (3/2-η) * f i y := by
      filter_upwards [(distance_top h.fine hx).eventually_ge_atTop n,
        hm.eventually_le_const zero_lt_one] with i hn hi
      have hp := inv_pos.mpr (a i).property
      have hy' : (distance (a i) y : ℝ) * m (b i) ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.floor_le (mul_pos hy hp).le)
          (m_nonneg (Length.in_band (b i).property))).trans ((mul_assoc _ _ _).trans_le hi)
      have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hxy hp.le)
      obtain ⟨hl, hu⟩ := hax _ (b i).property _ _ hn hle hy'
      dsimp only [f, t, observation]
      rw [mul_left_comm (d * _), mul_left_comm (D * _)]
      exact ⟨mul_le_mul_of_nonneg_left hl (sq_nonneg _),
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)⟩
    have hpow (A p : ℝ) := ((ht.rpow_const (p := p) (.inl
      (div_pos hy hx).ne')).const_mul A).mul (h.axis hS hg hη hc hy)
    exact ⟨le_of_tendsto_of_tendsto (hpow d _) (h.axis hS hg hη hc hx)
      (he.mono fun _ hi => hi.1), le_of_tendsto_of_tendsto (h.axis hS hg hη hc hx)
        (hpow D _) (he.mono fun _ hi => hi.2)⟩
  refine ⟨hη, fun x hx => ?_, d, D, hd, hD, hb⟩
  have hp : 0 < profile P 1 := zero_lt_one.trans_eq (h.profile_one hS hg hη hc).symm
  rcases le_total x 1 with h' | h'
  · exact lt_of_lt_of_le (by positivity) (hb x 1 hx h').1
  exact pos_of_mul_pos_right (hp.trans_le (hb 1 x zero_lt_one h').2) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
