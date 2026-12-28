module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Strip
import Mathlib.Tactic.Linarith

/-!
# Covering an edge strip by short pieces

The first interval subdivision gives pieces shorter than a fixed
fraction of the available gap. The second gives a covering by boxes
at the strip width, as required for the local deletion estimate.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open Pressure (box_mem_iff)

namespace Strip

variable {a t : ℤ} {k m g N d : ℕ} {p : Route}

theorem interval_cover (hd : 1 ≤ d) (hl : a ≤ t) (hu : t ≤ a + N) :
    ∃ b ∈ Finset.range (N / d + 1), a + ↑(b * d) ≤ t ∧ t ≤ a + ↑(b * d) + d := by
  let j := (t - a).toNat
  have hj : j ≤ N := by unfold j; omega
  refine ⟨j / d, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right hj)), ?_⟩
  have h₁ := Nat.div_mul_le_self j d
  have h₂ := Nat.mod_lt j hd
  have h₃ := Nat.mod_add_div j d
  rw [mul_comm d] at h₃
  have h₄ : (j : ℤ) = t - a := Int.toNat_of_nonneg (by omega)
  omega

/-- Distance at most the strip width from a specified segment. -/
def Near (k m d : ℕ) (p : Route) (a : ℤ) (x : Site) : Prop :=
  ∃ t : ℤ, a ≤ t ∧ t ≤ a + d ∧ ‖x - line k p t‖ ≤ (m : ℝ)

/-- All crossing bonds with both endpoints in this strip segment. -/
def tile (k m d : ℕ) (p : Route) (a : ℤ) : Finset LatticeBond := by
  classical
  exact (crossing (box (4 * k))).filter fun e =>
    Near k m d p a e.1 ∧ Near k m d p a (target e)

theorem mem_tile {e : LatticeBond} :
    e ∈ tile k m d p a ↔ e ∈ crossing (box (4 * k)) ∧
      Near k m d p a e.1 ∧ Near k m d p a (target e) := by
  classical
  exact Finset.mem_filter

theorem tile_patch (h₁ : -(4 * (k : ℤ)) ≤ a) (h₂ : a ≤ 4 * k)
    (hm : 1 ≤ m) (hm' : 256 * m ≤ g) (p : Route) :
    Patch k g m (tile k m (g / 256) p a) := by
  let d := g / 256
  let K := tile k m d p a
  let U := K.image Prod.fst ∪ K.image target
  let Z := (Finset.range (d / m + 1)).image (fun b => line k p (a + ↑(b * m)))
  have hn (x : Site) (hx : x ∈ U) : Near k m d p a x := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (mem_tile.mp he).2.1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (mem_tile.mp he).2.2
  refine ⟨line k p a, U, Z, line_norm p h₁ h₂, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
  · intro x hx
    obtain ⟨t, ht, ht', hx'⟩ := hn x hx
    have hd : (128 : ℝ) * (m + (d : ℝ)) ≤ g := by
      exact_mod_cast (show 128 * (m + d) ≤ g by unfold d; omega)
    have ht'' := line_distance k p ht ht'
    linarith only [hd, hx', ht'', norm_sub_le_norm_sub_add_norm_sub x (line k p t) (line k p a)]
  · have hz : Z.card ≤ d / m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    refine (Nat.mul_le_mul_right _ hz).trans ?_
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self d m
    unfold d at *
    omega
  · intro x hx
    obtain ⟨t, ht, ht', hx'⟩ := hn x hx
    obtain ⟨b, hb, hl, hu⟩ := interval_cover hm ht ht'
    let y := line k p (a + ↑(b * m))
    refine ⟨y, Finset.mem_image_of_mem _ hb, ?_⟩
    have he : ‖line k p t - y‖ ≤ (m : ℝ) := line_distance k p hl hu
    linarith only [hx', he, norm_sub_le_norm_sub_add_norm_sub x (line k p t) y,
      Nat.cast_nonneg (α := ℝ) m]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
