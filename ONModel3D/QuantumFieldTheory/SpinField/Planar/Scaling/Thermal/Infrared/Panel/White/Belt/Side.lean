module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Belt

/-! Expose the middle annulus in either order. Each step adds one disjoint strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Finset
open Scaling.Equator.Window

namespace Belt

variable {r k j : ℕ} {a : ℕ → ℝ}

def strip (r : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  Ramp.ball 0 r (a (j+1)) \ Ramp.ball 0 r (a j)

def «prefix» (r : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  Ramp.ball 0 r (a j) \ Ramp.ball 0 r (a 0)

def suffix (r : ℕ) (a : ℕ → ℝ) (k j : ℕ) :=
  Ramp.ball 0 r (a k) \ Ramp.ball 0 r (a (k-j))

theorem prefix_succ (r : ℕ) (ha : Monotone a) (j : ℕ) :
    «prefix» r a (j+1) = «prefix» r a j ∪ strip r a j := by
  rw [union_comm]
  exact (sdiff_union_sdiff_cancel (Ramp.ball_mono (ha (Nat.le_succ j)))
    (Ramp.ball_mono (ha (Nat.zero_le j)))).symm

theorem prefix_disjoint (r : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    Disjoint («prefix» r a j) (strip r a j) :=
  disjoint_sdiff.mono_left sdiff_subset

theorem suffix_succ (r : ℕ) (ha : Monotone a) (hj : j < k) :
    suffix r a k (j+1) = suffix r a k j ∪ strip r a (k-(j+1)) := by
  unfold strip
  rw [show k-(j+1)+1 = k-j by omega]
  exact (sdiff_union_sdiff_cancel (Ramp.ball_mono (ha (Nat.sub_le k j)))
    (Ramp.ball_mono (ha (Nat.sub_le_sub_left (Nat.le_succ j) k)))).symm

theorem suffix_disjoint (r : ℕ) (a : ℕ → ℝ) (hj : j < k) :
    Disjoint (suffix r a k j) (strip r a (k-(j+1))) := by
  unfold strip
  rw [show k-(j+1)+1 = k-j by omega]
  exact sdiff_disjoint.mono_right sdiff_subset

variable (g : Ramp.Gap 0 r ∅)

section

variable (h₀ : a 0 = g.low) (hk : a k = g.high)

include h₀ hk

theorem prefix_end : «prefix» r a k = g.middle := by
  rw [«prefix»,h₀,hk]
  rfl

theorem suffix_end : suffix r a k k = g.middle := by
  rw [suffix,Nat.sub_self,h₀,hk]
  rfl

end

theorem prefix_left (h₀ : a 0 = g.low) (_hk : a k = g.high)
    (ha : Monotone a) (_hj : j ≤ k) :
    g.left.band ∪ «prefix» r a j ⊆ Ramp.ball 0 r (a j) := by
  exact union_subset (sdiff_subset.trans (Ramp.ball_mono (h₀.symm.trans_le (ha (Nat.zero_le j))))) sdiff_subset

theorem prefix_right (_h₀ : a 0 = g.low) (hk : a k = g.high)
    (ha : Monotone a) (hj : j < k) :
    Disjoint g.right.band (Ramp.ball 0 r (a (j+1))) :=
  sdiff_disjoint.mono_right (Ramp.ball_mono ((ha hj).trans_eq hk))

theorem suffix_right (_h₀ : a 0 = g.low) (hk : a k = g.high)
    (ha : Monotone a) (_hj : j ≤ k) :
    Disjoint (g.right.band ∪ suffix r a k j) (Ramp.ball 0 r (a (k-j))) :=
  disjoint_union_left.mpr
    ⟨sdiff_disjoint.mono_right (Ramp.ball_mono ((ha (Nat.sub_le k j)).trans_eq hk)),
      sdiff_disjoint⟩

theorem suffix_left (h₀ : a 0 = g.low) (_hk : a k = g.high)
    (ha : Monotone a) (_hj : j < k) :
    g.left.band ⊆ Ramp.ball 0 r (a (k-(j+1))) :=
  sdiff_subset.trans (Ramp.ball_mono (h₀.symm.trans_le (ha (Nat.zero_le _))))

theorem disjoint_left : Disjoint g.left.band g.middle :=
  disjoint_sdiff.mono_left sdiff_subset

theorem disjoint_right : Disjoint g.right.band g.middle :=
  sdiff_disjoint.mono_right sdiff_subset

end Belt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
