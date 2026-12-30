module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Normalization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh

/-! Every sequence of rows with radii below a vanishing part of the
correlation length has a subsequence with a field limit, on the meshes
given by the radii and in unit axial normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open Length (Band input)
open Reheat (Growth Realization)
open scoped Topology

/-- The mesh with exactly r sites in a unit length. -/
def spacing (r : ℕ) (hr : 0 < r) : Spacing := ⟨(r:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hr)⟩

theorem radius_spacing {r : ℕ} (hr : 0 < r) : meshRadius (spacing r hr) = r := by
  have h : (spacing r hr).val ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
  rw [meshRadius_eq_floor h]
  change ⌊((r:ℝ)⁻¹)⁻¹⌋₊ = r
  rw [inv_inv,Nat.floor_natCast]

theorem axial_pos (b : Band) (r : ℕ) : 0 < axial (XY.freeState b) r :=
  free_axial_pos (Length.in_band b.property).1 _

/-- The multiplier with unit axial correlation at distance r. -/
def unit (b : Band) (r : ℕ) : Spacing :=
  ⟨(Real.sqrt (axial (XY.freeState b) r))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr (axial_pos b r))⟩

theorem unit_sq (b : Band) (r : ℕ) : (unit b r).val^2 * axial (XY.freeState b) r = 1 := by
  change ((Real.sqrt (axial (XY.freeState b) r))⁻¹)^2 * _ = 1
  rw [inv_pow,Real.sq_sqrt (axial_pos b r).le,inv_mul_cancel₀ (axial_pos b r).ne']

variable {S : LatticeFamily} {η c C : ℝ} {b : ℕ → Band} {r : ℕ → ℕ}

theorem extract (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (hm : Tendsto (fun i => (r i : ℝ) * m (b i)) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (P : FieldLaw 2), StrictMono k ∧
      Realization S (fun i => b (k i)) (fun i => spacing (r (k i)) (hr (k i)))
        (fun i => unit (b (k i)) (r (k i))) P := by
  let a (i : ℕ) := spacing (r i) (hr i)
  let z (i : ℕ) := unit (b i) (r i)
  have ha : Vanishing a :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)
  have hu (i : ℕ) : (z i).val^2 * axial (XY.freeState (b i)) (meshRadius (a i)) = 1 := by
    rw [radius_spacing]
    exact unit_sq _ _
  obtain ⟨n,d,_,hd,hden⟩ := hg.density hη hc
  have hb : Reheat.BoxBound (fun i => XY.freeState (b i)) a (fun i _ => z i) (1/d) := by
    refine Reheat.box_bound_of_density (z := fun i _ => z i) ha
      (Eventually.of_forall fun i => input (b i)) hd ?_
      (Eventually.of_forall fun i => (hu i).le)
    filter_upwards [ht.eventually_ge_atTop n,hm.eventually_le_const zero_lt_one] with i hi hi'
    rw [radius_spacing]
    exact hden _ (b i).property _ hi hi'
  obtain ⟨k,P,hk,hP⟩ := Reheat.extract_of_box (z := z) hS hb
  refine ⟨k,P,hk,ha.comp hk.tendsto_atTop,?_,?_,hP⟩
  · refine (hm.comp hk.tendsto_atTop).congr fun i => ?_
    change (r (k i) : ℝ) * m (b (k i)) = ((r (k i) : ℝ)⁻¹)⁻¹ * m (b (k i))
    rw [inv_inv]
  · exact tendsto_const_nhds.congr fun i => (hu (k i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
