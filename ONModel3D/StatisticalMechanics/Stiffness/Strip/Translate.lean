module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Excess
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Reindex
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Shift

/-! The marked kernel, the conditional covariance of the signs and the potential of
a source move with the environment under lattice translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open Function MeasureTheory
open Color
open Directional (adjacent mem_adjacent)
open Mark (Axes)
open Stiffness.Compact (bulk)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
variable {N : ℕ+} {β s : ℝ} {a : Site → ℝ} {Λ : Finset Site} {c x y : Site}

theorem adjacent_shift (c x : Site) : adjacent (c + x) = move c (adjacent x) := by
  ext y
  rw [show y = c + (y - c) by abel, mem_move, mem_adjacent, mem_adjacent]
  refine exists_congr fun i => ?_
  rw [add_assoc, add_sub_assoc, add_right_inj, add_right_inj]

theorem coupling_shift (β : ℝ) (c x y : Site) :
    coupling β (c + x) (c + y) = coupling β x y := by
  simp only [coupling, adjacent_shift, mem_move]

theorem exteriorField_shift (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (c x : Site) :
    exteriorField β s (move c Λ) a (c + x) = exteriorField β s Λ (fun z => a (c + z)) x := by
  rw [exteriorField, exteriorField]
  congr 1
  have h : adjacent (c + x) \ move c Λ = move c (adjacent x \ Λ) := by
    ext y
    rw [show y = c + (y - c) by abel, adjacent_shift]
    simp only [Finset.mem_sdiff, mem_move]
  rw [h, move, Finset.sum_map]
  rfl

/-- The translation of a region. -/
def slide (c : Site) (Λ : Finset Site) : ↥Λ ≃ ↥(move c Λ) where
  toFun x := ⟨c + x.val, (mem_move c x.val).mpr x.property⟩
  invFun y := ⟨y.val - c, (mem_move c (y.val - c)).mp (by
    rw [add_sub_cancel]
    exact y.property)⟩
  left_inv x := Subtype.ext (add_sub_cancel_left c x.val)
  right_inv y := Subtype.ext (add_sub_cancel c y.val)

theorem boxKernel_shift (β s : ℝ) (Λ : Finset Site) (a : Site → ℝ) (c x y : Site) :
    boxKernel β s (move c Λ) a (c + x) (c + y) = boxKernel β s Λ (fun z => a (c + z)) x y := by
  rw [boxKernel, boxKernel]
  by_cases h : x ∈ Λ ∧ y ∈ Λ
  · have h' : c + x ∈ move c Λ ∧ c + y ∈ move c Λ :=
      ⟨(mem_move c x).mpr h.1, (mem_move c y).mpr h.2⟩
    rw [dite_eq_left h, dite_eq_left h']
    have hk := kernel_reindex (slide c Λ) (J := fun i j => coupling β i.val j.val)
      (ℓ := fun i => exteriorField β s (move c Λ) a i.val) (fun i => a i.val) ⟨x, h.1⟩ ⟨y, h.2⟩
    refine Eq.trans hk.symm ?_
    congr 1
    · funext i j
      exact coupling_shift β c i.val j.val
    · funext i
      exact exteriorField_shift β s Λ a c i.val
  · rw [dite_eq_right h, dite_eq_right (by rwa [mem_move, mem_move])]

theorem kernel_shift (β s : ℝ) (a : Site → ℝ) (c x y : Site) :
    kernel β s (fun z => a (c + z)) x y = kernel β s a (c + x) (c + y) := by
  rw [kernel, kernel]
  exact (Equiv.addLeft c).finsetCongr.iSup_congr fun Λ => boxKernel_shift β s Λ a c x y

theorem correlation_shift (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (s : ℝ) (c x y : Site) :
    correlation β s (fun z => a (c + z)) x y = correlation β s a (c + x) (c + y) := by
  have h := Frozen.integral_state_move (Frozen.bond_nonneg hβ ha) (Frozen.site s a) c
    ((Frozen.continuous_sign x).mul (Frozen.continuous_sign y))
  have hb : Frozen.movedBond c (Frozen.bond β a) = Frozen.bond β fun x => a (c + x) := by
    funext e
    simp only [Frozen.movedBond, Frozen.bond, target, add_assoc]
  rw [hb] at h
  exact h.symm

theorem excess_shift (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (c x y : Site) :
    excess β (fun z => a (c + z)) x y = excess β a (c + x) (c + y) := by
  rw [excess, excess, kernel_shift, covariance, covariance, correlation_shift hβ ha,
    Retain.magnet_shift hβ ha, Retain.magnet_shift hβ ha]

/-- The potential of a translated constant source. -/
theorem bulk_shift (hβ : 0 ≤ β) (E : Axes N) (R : ℕ) (Q : Finset Site) (c x : Site)
    (η : SpinConfiguration N) :
    bulk β E R (move c Q) 1 (c + x) η = bulk β E R Q 1 x (shift c η) := by
  change (∑ y ∈ move c Q, excess β (amplitude E.p η) (c + x) y * (1 : Site → ℝ) y) / _ =
    (∑ y ∈ Q, excess β (amplitude E.p (shift c η)) x y * (1 : Site → ℝ) y) / _
  rw [Retain.height_shift hβ, move, Finset.sum_map]
  refine congrArg (· / _) (Finset.sum_congr rfl fun y _ => ?_)
  exact congrArg (· * 1) (excess_shift hβ (amplitude_nonneg' E.p η) c x y).symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
