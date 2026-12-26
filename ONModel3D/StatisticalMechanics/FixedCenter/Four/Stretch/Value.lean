module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Range

/-! The drift, amplitude, and terminal length all depend on just the two incident positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch

open MeasureTheory Four.Stream
open Leaf (Side)
open Spot (level value ends atSide)

variable {N : ℕ+} {V E : Type} (G : Graph N V E)
  {C δ s : ℝ} {x x' : Snapshot N V E} {j : Spot.Site V E} {i : Side E}
open scoped ComplexConjugate

theorem drift_values (x : Snapshot N V E) (i : Side E) :
    G.drift x.1 (i, true) =
      value G (atSide G true i) x.1 true * conj (value G (atSide G false i) x.1 true) := rfl

theorem amp_values (x : Snapshot N V E) (i : Side E) :
    G.amp x.1 true i = ‖value G (atSide G true i) x.1 true‖ *
      ‖value G (atSide G false i) x.1 true‖ := Rotation.amp_eq G x.1 i

theorem distinct (i : Side E) : atSide G true i ≠ atSide G false i := by
  simp [Spot.atSide]

theorem norm_level (hc : 1 ≤ C) (j : Spot.Site V E) (x : Snapshot N V E) :
    ‖value G j x.1 true‖ = level G C j x.1 * Spot.scale C j :=
  (div_mul_cancel₀ _ (Spot.scale_pos hc j).ne').symm

theorem norm_ratio (hc : 1 ≤ C) (hr : 0 < level G C j x.1) (x' : Snapshot N V E) :
    ‖value G j x'.1 true‖ =
      level G C j x'.1 / level G C j x.1 * ‖value G j x.1 true‖ := by
  rw [norm_level G hc, norm_level G hc, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem inactive (hv : ∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true)
    (hm : x'.2 = x.2) (s : ℝ) (hi : i ∉ ends G j) :
    G.amp x'.1 true i = G.amp x.1 true i ∧
      G.T x'.1 s x'.2 true i = G.T x.1 s x.2 true i := by
  have he := not_or.mp (fun h => hi ((Spot.mem_ends G).mpr h))
  have hx : G.drift x'.1 (i, true) = G.drift x.1 (i, true) := by
    rw [drift_values G x', drift_values G x, hv _ he.1, hv _ he.2]
  simp only [Graph.amp, Graph.T, Graph.Z, hm, hx, and_self]

theorem amp_zero (hc : 1 ≤ C) (hr : level G C j x.1 = 0) (hi : i ∈ ends G j) :
    G.amp x.1 true i = 0 := by
  have hz : ‖value G j x.1 true‖ = 0 := by rw [norm_level G hc j x, hr, zero_mul]
  rw [amp_values]
  rcases (Spot.mem_ends G).mp hi with he|he
  · rw [he, hz, zero_mul]
  rw [he, hz, mul_zero]

theorem amp_ratio (hc : 1 ≤ C) (hr : 0 < level G C j x.1)
    (hv : ∀ l, l ≠ j → value G l x'.1 true = value G l x.1 true)
    (hi : i ∈ ends G j) :
    G.amp x'.1 true i = level G C j x'.1 / level G C j x.1 * G.amp x.1 true i := by
  rw [amp_values, amp_values]
  rcases (Spot.mem_ends G).mp hi with he|he
  · have hne := (distinct G i).symm.trans_eq he
    rw [he, hv _ hne, norm_ratio G hc hr x', mul_assoc]
  have hne := (distinct G i).trans_eq he
  rw [he, hv _ hne, norm_ratio G hc hr x', mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Stretch
end
