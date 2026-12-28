module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! The unit measurement and mass cutoff survive replacing the mesh
by an asymptotically equal one. The temperature and field multiplier
are unchanged on each row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band input)
open QFTInfra.Foundation
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a d z : ℕ → Spacing}
  {b : ℕ → Band} {η c C : ℝ}

theorem Realization.change_unit (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hd : Vanishing d) (ht : Tendsto (fun i => (d i).val / (a i).val) atTop (𝓝 1)) :
    Tendsto (fun i => (z i).val ^ 2 * axial (XY.freeState (b i)) (meshRadius (d i)))
      atTop (𝓝 1) := by
  have hr : Tendsto (fun i => (a i).val * meshRadius (d i)) atTop (𝓝 1) := by
    have hu := (distance_limit hd zero_lt_one).div ht one_ne_zero
    rw [div_one] at hu
    refine hu.congr' ?_
    filter_upwards [Tendsto.eventually_le_const zero_lt_one hd] with i hi
    rw [Pi.div_apply, distance, one_mul, meshRadius_eq_floor hi, div_div_eq_mul_div]
    have hp : 0 < (d i).val := (d i).property
    field_simp
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hx : (Pi.single 0 1 : Point 2) ≠ 0 := fun he => by simpa using congrFun he 0
  rw [← h.profile_one hS hg hη hc]
  exact (moving_limit hS h.fine hD (hb b a z P h) h.field hx
    (position_axis (y := fun i => meshRadius (d i)) hr)).1

theorem Realization.change_mesh (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (ht : Tendsto (fun i => (d i).val / (a i).val) atTop (𝓝 1)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Realization S (b ∘ k) (d ∘ k) (z ∘ k) P := by
  have hd : Vanishing d := by
    have hv := ht.mul (show Tendsto (fun i => (a i).val) atTop (𝓝 0) from h.fine)
    rw [mul_zero] at hv
    exact hv.congr fun i => div_mul_cancel₀ _ (a i).property.ne'
  have hm : Tendsto (fun i => (d i).val⁻¹ * m (b i)) atTop (𝓝 0) := by
    have hv := h.mass.div ht one_ne_zero
    rw [div_one] at hv
    refine hv.congr fun i => ?_
    rw [Pi.div_apply]
    have ha : 0 < (a i).val := (a i).property
    have hb : 0 < (d i).val := (d i).property
    field_simp
  have hu := h.change_unit hS hg hη hc hd ht
  obtain ⟨N, A, _, hA, hden⟩ := hg.density hη hc
  have hw : ∀ᶠ i in atTop, (meshRadius (d i) : ℝ) * m (b i) ≤ 1 := by
    filter_upwards [Tendsto.eventually_le_const zero_lt_one hd, hm.eventually_le_const zero_lt_one]
      with i hi hj
    rw [meshRadius_eq_floor hi]
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr (d i).property.le))
      (m_nonneg (Length.in_band (b i).property))).trans hj
  have hb : BoxBound (fun i => XY.freeState (b i)) d (fun i _ => z i) (2 / A) := by
    refine box_bound_of_density hd (Eventually.of_forall fun i => input (b i))
      hA ?_ (hu.eventually_le_const one_lt_two)
    filter_upwards [hw, (meshRadius_tendsto hd).eventually_ge_atTop N] with i hi hj
    exact hden _ (b i).property _ hj hi
  obtain ⟨k, Y, hk, hy⟩ := extract_of_box hS hb
  have he : P = Y := same_mesh_limit (b := b ∘ k) (z := z ∘ k) (a := a ∘ k) (d := d ∘ k)
    hS (h.field.1.comp hk.tendsto_atTop) hy.1 (ht.comp hk.tendsto_atTop)
  subst Y
  exact ⟨k, hk, hd.subseq hk, hm.comp hk.tendsto_atTop, hu.comp hk.tendsto_atTop, hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
