module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Band
import Mathlib.Tactic.Linarith

/-! Summability of distant shells and of contact shells after a homogeneous subtraction. The finite initial segment needs no local expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion

open Filter MeasureTheory
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Vector} {a b c d B R : ℝ}


def shrinking (R B : ℝ) (j : ℕ) := R * (B^j)⁻¹

theorem shrinking_pos (hR : 0 < R) (hB : 1 < B) (j : ℕ) : 0 < shrinking R B j :=
  mul_pos hR (inv_pos.mpr (pow_pos (one_pos.trans hB) _))

theorem shrinking_anti (hR : 0 < R) (hB : 1 < B) : Antitone (shrinking R B) :=
  fun _ _ hij => mul_le_mul_of_nonneg_left
    (by simpa only [one_div] using
      (one_div_le_one_div_of_le (pow_pos (one_pos.trans hB) _) (pow_le_pow_right₀ hB.le hij))) hR.le

theorem shrinking_limit (R : ℝ) (hB : 1 < B) :
    Tendsto (shrinking R B) atTop (𝓝 0) := by
  unfold shrinking
  simpa only [inv_pow,mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (one_pos.trans hB)).le
      (inv_lt_one_of_one_lt₀ hB)).const_mul R

variable {f : Vector → E}

theorem shells_summable {a : ℕ → ℝ} (ha : Antitone a) (h₀ : ∀ j, 0 < a j)
    (ht : Tendsto a atTop (𝓝 0))
    (hf : ∃ δ > 0, IntegrableOn f (puncture δ)) :
    Summable fun j => ∫ z in band 0 (a (j+1)) (a j), f z := by
  obtain ⟨δ,hδ,hf⟩ := hf
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  let U j := band 0 (a (j+N+1)) (a (j+N))
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact (band_disjoint (x := 0) (ha (show i+N+1 ≤ j+N by omega))).symm
    exact band_disjoint (x := 0) (ha (show j+N+1 ≤ i+N by omega))
  have hu : IntegrableOn f (⋃ j, U j) := by
    refine hf.mono_set ?_
    intro z hz
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    change _ ≤ radius (z-0) ∧ radius (z-0) < _ at hj
    rw [sub_zero] at hj
    refine ⟨norm_pos_iff.mpr ?_,(norm_le_radius z).trans_lt
      (hj.2.trans_le ((ha (Nat.le_add_left _ _)).trans hN.le))⟩
    intro he
    have hc := (h₀ _).trans_le hj.1
    simp [he,radius] at hc
  refine (summable_nat_add_iff N).mp ?_
  exact (hasSum_integral_iUnion (fun _ => band_measurable _ _ _) hd hu).summable

theorem exterior_summable {a : ℕ → ℝ} (ha : Monotone a)
    (hf : IntegrableOn f {y | a 0 ≤ radius (y-x)}) :
    Summable fun j => ∫ y in band x (a j) (a (j+1)), f y := by
  let U j := band x (a j) (a (j+1))
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact band_disjoint (ha h)
    exact (band_disjoint (ha h)).symm
  have hu : IntegrableOn f (⋃ j, U j) := hf.mono_set (Set.iUnion_subset fun j _ hj =>
    (ha (Nat.zero_le j)).trans hj.1)
  exact (hasSum_integral_iUnion (fun _ => band_measurable _ _ _) hd hu).summable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
