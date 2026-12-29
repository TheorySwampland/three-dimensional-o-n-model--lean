module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Differential
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Tactic.Linarith

/-! Translations and the entire block sum preserve the common
regular core. The reverse operator acts only after collecting the
fine translations, including the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open Reference Reading Reading.Orbit MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)
    (hh : Homogeneous q)

open StatisticalMechanics LocalTest
open Reading.Orbit renaming weight → stageWeight
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)

theorem slice_summable (h : regular hk) (k : ℕ) :
    Summable (fun r => stageWeight k r * ‖(source hk).slice cubes r h.val‖) :=
  (LocalTest.sum k ⟨_,h.property.1⟩).summable

theorem slice_hasSum (h : regular hk) :
    HasSum (fun r => (source hk).slice cubes r h.val) h.val := by
  have hs : Summable (fun r => ‖(source hk).slice cubes r h.val‖) := by
    simpa only [Orbit.weight,pow_zero,one_mul] using slice_summable hk h 0
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [Sample.sum_slice]
  exact h.property.1.1

theorem atom_hasSum (u : Site) (h : regular hk) :
    HasSum (fun r => atom hk r u h.val) (translate hh u h.val) := by
  simpa only [translate_atom hk hh] using (translate hh u).hasSum (slice_hasSum hk h)

include hh in
theorem atom_isometry (r : ℕ) (u : Site) (f : Hilbert q) :
    ‖atom hk r u f‖ = ‖(source hk).slice cubes r f‖ := by
  simpa only [← toReal_eLpNorm,Nat.cast_ofNat,Lp.norm_def] using atom_norm hk hh r u f 2

theorem translate_regular (u : Site) (h : regular hk) : translate hh u h.val ∈ regular hk := by
  refine ⟨?_,fun p => ?_⟩
  · obtain ⟨R,hR⟩ := (eventually_subset_box ({u} : Finset Site)).exists
    have hu := Critical.mem_box_norm.mp (hR (mem_singleton_self u))
    rw [← (atom_hasSum hk hh u h).tsum_eq]
    refine rapid_series hk (N := fun r => R+r+1)
      (fun r => atom_local hk r u h.val ?_) ?_ ?_
    · intro x hx
      rw [mem_move_box] at hx
      rw [Critical.mem_box_norm,Nat.cast_add,add_comm]
      have he := norm_add_le (x-u) u
      rw [sub_add_cancel] at he
      exact he.trans (add_le_add hx hu)
    · simp_rw [atom_isometry hk hh]
      simpa only [Orbit.weight,pow_zero,one_mul] using slice_summable hk h 0
    intro k
    simp_rw [atom_isometry hk hh]
    refine Summable.of_nonneg_of_le (fun r =>
      mul_nonneg (zero_le_one.trans (weight_one ..)) (norm_nonneg _)) ?_
      ((slice_summable hk h k).mul_left ((R+2:ℝ)^k))
    intro r
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold stageWeight
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) R,Nat.cast_nonneg (α := ℝ) r]
  rw [memLp_iff,eLpNorm_congr_ae (translate_ae hh u h.val),
    eLpNorm_comp_measurePreserving (Lp.memLp h.val).aestronglyMeasurable (shift_preserves hh u)]
  exact h.property.2 p

def shiftMap (u : Site) : Module.End ℝ (regular hk) :=
  (translate hh u).toLinearMap.restrict fun f hf => translate_regular hk hh u ⟨f,hf⟩

theorem shiftMap_apply (u : Site) (h : regular hk) :
    (shiftMap hk hh u h).val = translate hh u h.val := rfl

theorem shiftMap_zero : shiftMap hk hh 0 = 1 := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  rw [shiftMap_apply,translate_zero]
  rfl

theorem shiftMap_add (u v : Site) :
    shiftMap hk hh (u+v) = (shiftMap hk hh u).comp (shiftMap hk hh v) := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  rw [shiftMap_apply,translate_add]
  rfl

def block : Module.End ℝ (regular hk) := ∑ u ∈ box m, shiftMap hk hh u

theorem block_apply (h : regular hk) :
    (block hk hh h).val = ∑ u ∈ box m, translate hh u h.val := by
  simp only [block,LinearMap.sum_apply,Submodule.coe_sum,shiftMap_apply]

variable {hk} (e : Estimates hk)

def advance : Module.End ℝ (regular hk) := (LocalTest.reverse e).comp (block hk hh)

theorem advance_apply (h : regular hk) :
    (advance hh e h).val = ∑ u ∈ box m, step hk (translate hh u h.val) := by
  change step hk (block hk hh h).val = _
  rw [block_apply,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
