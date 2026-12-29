module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Equivariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Enlarge each layer of the interaction sum just enough to
include every translate touching the inner half of the fine box.
Only radii greater than half the outer width can contribute. -/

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

def rim (D r : ℕ) : Finset Site := box (D/2+r) \ box D

theorem rim_large {D r : ℕ} {u : Site} (hu : u ∈ rim D r) : D < 2*r := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hu
  have hd : D < D/2+r := by
    contrapose! h'
    exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp h).trans (Nat.cast_le.mpr h'))
  omega

theorem rim_subset (D r : ℕ) : rim D r ⊆ box (2*r) := by
  intro u hu
  have he := rim_large hu
  exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (mem_sdiff.mp hu).1).trans
    (Nat.cast_le.mpr (by omega)))

theorem rim_cover {D : ℕ} {i : Site} (hi : i ∈ box (D/2)) (r : ℕ) :
    move i (box r) ⊆ box D ∪ rim D r := by
  intro u hu
  refine mem_union.mpr (or_iff_not_imp_left.mpr fun h => mem_sdiff.mpr ⟨?_,h⟩)
  rw [Critical.mem_box_norm,Nat.cast_add,add_comm]
  have he := norm_add_le (u-i) i
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add ((mem_move_box ..).mp hu) (Critical.mem_box_norm.mp hi))

theorem rim_card (D r : ℕ) : ((rim D r).card:ℝ) ≤ 64 * stageWeight 3 r := by
  refine (Nat.cast_le.mpr (card_le_card (rim_subset D r))).trans ?_
  rw [PhaseDiagram.Pressure.box_card,Orbit.weight]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(2*(r:ℝ))+1 ≤ 4*(r+1) by linarith) 3).trans_eq ?_
  rw [mul_pow]
  norm_num

def extension (h : regular hk) (D r : ℕ) : regular hk :=
  ⟨_,contribution_regular hk (rim D r) r h⟩

theorem extension_zero (h : regular hk) {D r : ℕ} (hd : 2*r ≤ D) :
    extension hk h D r = 0 := by
  apply Subtype.ext
  exact sum_eq_zero fun u hu => False.elim ((rim_large hu).not_ge hd)

theorem extension_local (h : regular hk) (D r : ℕ) :
    (source hk).localize (cubes.box (2*r+r+1)) (extension hk h D r).val =
      (extension hk h D r).val :=
  contribution_local hk (rim_subset D r) le_rfl h

open Reading.Orbit.Insertion (moment)

include hh in
theorem extension_bound (h : regular hk) (D r p : ℕ) (hp : 2 ≤ p) :
    moment p (extension hk h D r) ≤ 64 * Moment.price hk 3 p h.val r := by
  refine (finite_lp (rim D r) (fun u => atom hk r u h.val) (show 1 ≤ p by omega)
    (fun u _ => atom_moment hk r u h.val p)).trans ?_
  simp only [atom_norm hk hh,sum_const,nsmul_eq_mul]
  rw [Moment.price,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rim_card D r) lpNorm_nonneg

include hh in
theorem extension_series (h : regular hk) (D p : ℕ) (hp : 2 ≤ p) :
    Summable (fun r => moment p (extension hk h D r)) :=
  Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg)
    (fun r => extension_bound hk hh h D r p hp)
    ((Moment.total hk 3 p hp h).summable.mul_left 64)

include hh in
theorem extension_norm (h : regular hk) (D : ℕ) :
    Summable (fun r => ‖(extension hk h D r).val‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun r => Moment.two_le (le_refl 2) (regular_moment (extension hk h D r) 2))
    (extension_series hk hh h D 2 le_rfl)

include hh in
theorem extension_weighted (h : regular hk) (D k : ℕ) :
    Summable (fun r => stageWeight k (2*r+r+1) * ‖(extension hk h D r).val‖) := by
  refine Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (norm_nonneg _)) ?_
    ((Moment.total hk (k+3) 2 le_rfl h).summable.mul_left (3^k * 64))
  intro r
  have hu : stageWeight k (2*r+r+1) ≤ 3^k * stageWeight k r := by
    unfold stageWeight
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    push_cast
    linarith
  have hb := (Moment.two_le (le_refl 2) (regular_moment (extension hk h D r) 2)).trans
    (extension_bound hk hh h D r 2 le_rfl)
  refine (mul_le_mul hu hb (norm_nonneg _)
    (mul_nonneg (by positivity) (zero_le_one.trans (weight_one ..)))).trans_eq ?_
  unfold Moment.price stageWeight
  rw [pow_add]
  ring

def correction (hh : Homogeneous q) (h : regular hk) (D : ℕ) : regular hk :=
  ⟨∑' r, (extension hk h D r).val,by
    have hs := extension_norm hk hh h D
    refine ⟨rapid_series hk (extension_local hk h D) hs (extension_weighted hk hh h D),
      fun p => ?_⟩
    rcases le_total p 2 with hp | hp
    · exact (Lp.memLp _).mono_exponent (by exact_mod_cast hp)
    exact (series_lp (by omega : 1 ≤ p) hs.of_norm
      (fun r => regular_moment (extension hk h D r) p)
      (extension_series hk hh h D p hp)).1⟩

theorem correction_bound (h : regular hk) (D p : ℕ) (hp : 2 ≤ p) :
    moment p (correction hk hh h D) ≤ ∑' r, moment p (extension hk h D r) :=
  (series_lp (by omega : 1 ≤ p) (extension_norm hk hh h D).of_norm
    (fun r => regular_moment (extension hk h D r) p)
    (extension_series hk hh h D p hp)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
