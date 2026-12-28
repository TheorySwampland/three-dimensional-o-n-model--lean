module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transport

/-! Normalizing a returning box law does not require the strict
correlation-length powers. The density estimate is used only to keep
the axial normalization positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Decay.Flat (mesh mesh_val meshRadius_mesh mesh_vanishing)
open Reheat (profile zoomUnit)
open Collision (DoubleCollision)
open scoped Topology

variable {P : FieldLaw 2} {D c : ℝ} {S : LatticeFamily}

/-- A real change of field unit with positive multiplier preserves the
two coincident positive and two coincident negative insertions. -/
theorem double_map (h : DoubleCollision P) (r : ℝ) :
    DoubleCollision (P.map (fun ω => r • ω)) := by
  intro x y hxy f g hf hg
  have ht := (h x y hxy f g hf hg).const_mul ((r : ℂ) ^ (2 + 2 : ℕ))
  rw [mul_zero] at ht
  simp only [Collision.moment_map_smul]
  exact ht

theorem Origin.double_iff (h : Origin D P) (hc : 0 < c) (hd : Density D c) :
    DoubleCollision (normalized P) ↔ DoubleCollision P := by
  have hp := Real.sqrt_pos.mpr (hc.trans_le (h.profile_one hd))
  refine ⟨fun h' => ?_, fun h' => double_map h' _⟩
  have he := double_map h' (Real.sqrt (profile P 1))
  rw [normalized, map_smul_map_smul, mul_inv_cancel₀ hp.ne'] at he
  simp only [one_smul] at he
  rwa [show P.map (fun ω => ω) = P from ProbabilityMeasure.toMeasure_injective Measure.map_id] at he

theorem Origin.reheat (h : Origin D P) (hS : IsRawField S) (hc : 0 < c) (hd : Density D c) :
    normalized P ∈ Reheat.family S := by
  have hp := hc.trans_le (h.profile_one hd)
  obtain ⟨b, u, hu, _, hm, hl⟩ := h
  let w i := rowUnit (b i) (mesh (u i))
  let z i := zoomUnit (w i) hp
  refine ⟨b, mesh ∘ u, z, mesh_vanishing hu, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, mesh_val, inv_inv] using hm
  · have ht := (rateAt_limit (v := u) hu hl one_pos
      (Eventually.of_forall fun _ => (one_mul _).symm)).div_const (profile P 1)
    rw [div_self hp.ne'] at ht
    refine ht.congr fun i => ?_
    simp only [Function.comp_apply, meshRadius_mesh, z, Reheat.zoomUnit_sq, div_mul_eq_mul_div]
    rfl
  · have he (i : ℕ) :
        law (XY.freeState (b i)) S (fun _ => z i) (mesh (u i)) =
          (row (b i) (u i)).map (fun ω => (Real.sqrt (profile P 1))⁻¹ • ω) := by
      have hs : law (XY.freeState (b i)) S (rowUnit (b i)) (mesh (u i)) =
          row (b i) (u i) := by
        change _ = (XY.freeState (b i)).map (latticeField (rowUnit (b i)) (mesh (u i)))
        rw [← (lattice_scaled hS (rowUnit (b i))).eq_latticeField]
        rfl
      rw [law_change _ hS (rowUnit (b i)), hs]
      simp only [z, w, zoomUnit, mul_div_cancel_right₀ _ (rowUnit (b i) (mesh (u i))).property.ne']
    simp only [Function.comp_apply, he]
    exact fieldLimit_map_smul hl tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
