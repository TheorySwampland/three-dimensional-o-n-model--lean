module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot

/-! An arm of arbitrary length can be replaced by two bounded
buffers. Weak monotonicity in the common lattice then gives a price
in terms of four local entropies alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open Slot

variable {S : Finset Sweep.Site → ℝ} {X H G J Y : Set ℂ}

def price (S : Finset Sweep.Site → ℝ) (X H G : Set ℂ) :=
  average S (X ∪ H) - average S H + (average S (X ∪ G) - average S G)

theorem reverse (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hg : Sweep.Window G) (hy : Sweep.Window Y)
    (hd : Disjoint X G) (ha : Disjoint Y (X ∪ G)) :
    average S Y - average S (X ∪ Y) ≤ average S (X ∪ G) - average S G := by
  have h := mutualCost_le_exteriorCost he hx hy hx (hx.union hg)
    (Subset.refl X) subset_union_left ha
  rw [mutualCost,exteriorCost,show (X ∪ G) \ X = G by grind] at h
  linarith only [h]

theorem forward (hs : Submodular S)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hj : Sweep.Window J)
    (ha : H ⊆ J) (hd : Disjoint X J) :
    average S (X ∪ J) - average S J ≤ average S (X ∪ H) - average S H := by
  have h := average_submodular hs (hx.union hh) hj
  rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,
    inter_eq_left.mpr ha,union_assoc,union_eq_right.mpr ha] at h
  linarith only [h]

theorem upper (hs : Submodular S) (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hj : Sweep.Window J) (hy : Sweep.Window Y)
    (ha : H ⊆ J) (hd : Disjoint X G) (hw : Disjoint (J ∪ Y) (X ∪ G)) :
    charge S X J Y ≤ price S X H G := by
  rw [charge_eq S hx hj hy,union_assoc,price]
  have hl := forward hs hx hh hj ha (hw.symm.mono subset_union_left subset_union_left)
  have hr := reverse he hx hg (hj.union hy) hd hw
  linarith only [hl,hr]

theorem nonneg (he : ExteriorMonotone S)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (hd : Disjoint X G) (hw : Disjoint H (X ∪ G)) :
    0 ≤ price S X H G := by
  unfold price
  linarith only [reverse he hx hg hh hd hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Buffer
end
