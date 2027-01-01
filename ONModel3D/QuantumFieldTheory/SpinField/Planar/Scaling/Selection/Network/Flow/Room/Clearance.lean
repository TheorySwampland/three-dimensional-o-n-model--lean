module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Prepare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the selected period sphere to the clearance, uniformly over all nonempty diagrams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology
variable {x y : Point 2}

theorem nearest (hw : w.1 ≠ 0) (y : Point 2) :
    ∃ i, clearance w y = max (radius (y-(w.2 i).center)) (w.2 i).first := by
  have : Nonempty (Fin w.1) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hw)
  obtain ⟨i,hi⟩ := reach_attained (z := centers w) (s := units w) (Volume.center y)
  rw [Volume.dist_center] at hi
  exact ⟨i,(clearance_eq w y).trans hi⟩

theorem clearance_pos (hw : w.1 ≠ 0) (y : Point 2) : 0 < clearance w y := by
  obtain ⟨i,hi⟩ := nearest hw y
  rw [hi]
  exact (w.2 i).first_pos.trans_le (le_max_right _ _)

theorem clearance_le (y : Point 2) (i : Fin w.1) :
    clearance w y ≤ max (radius (y-(w.2 i).center)) (w.2 i).first :=
  ciInf_le (Set.finite_range _).bddBelow i

theorem clearance_ge (hw : w.1 ≠ 0)
    (hi : ∀ i, d ≤ max (radius (y-(w.2 i).center)) (w.2 i).first) :
    d ≤ clearance w y := by
  obtain ⟨i,he⟩ := nearest hw y
  exact (hi i).trans_eq he.symm

theorem octave_bounds (F : Frame κ) (hd : 0 < d) :
    F.period^(F.octave d) ≤ d ∧ d < F.period^(F.octave d) * F.period := by
  have h₁ := Int.floor_le (Real.logb F.period d)
  have h₂ := Int.lt_floor_add_one (Real.logb F.period d)
  rw [Real.le_logb_iff_rpow_le F.period_gt hd,Real.rpow_intCast] at h₁
  rw [Real.logb_lt_iff_lt_rpow F.period_gt hd,Real.rpow_add F.period_pos,Real.rpow_one,
    Real.rpow_intCast] at h₂
  exact ⟨h₁,h₂⟩

theorem around_power (F : Frame κ) (m : ℕ) (w : Family) (y : Point 2) :
    ∃ p : ℤ, (F.around m w y).2.val = F.period^p :=
  ⟨F.octave (clearance w y)-m,rfl⟩

theorem around_mul (F : Frame κ) (m : ℕ) (w : Family) (y : Point 2) :
    F.period^m*(F.around m w y).2.val = F.period^(F.octave (clearance w y)) := by
  change F.period^m * F.period^(F.octave (clearance w y)-(m:ℤ)) = _
  rw [← zpow_natCast,← zpow_add₀ F.period_pos.ne',show (m:ℤ)+(F.octave (clearance w y)-m) = F.octave (clearance w y) by omega]

theorem around_le (F : Frame κ) (m : ℕ) (hw : w.1 ≠ 0) (y : Point 2) :
    F.period^m*(F.around m w y).2.val ≤ clearance w y := by
  rw [around_mul]
  exact (octave_bounds F (clearance_pos hw y)).1

theorem clearance_lt (F : Frame κ) (N : Tuning κ) (hw : w.1 ≠ 0) (y : Point 2) :
    clearance w y < reduction F N * (F.around N.fine w y).2.val := by
  rw [reduction,mul_assoc,around_mul,mul_comm]
  exact (octave_bounds F (clearance_pos hw y)).2

theorem Margins.pit (h : Margins F N) (q : Sphere) :
    F.pit N q = q.2.val / F.period^N.hollow := by
  rw [Frame.pit,h.core,zero_add,div_eq_mul_inv,mul_comm]
  rfl

theorem Margins.core_eq (h : Margins F N) (q : Sphere) : F.core N q = q := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (F.period^N.core)⁻¹ * q.2.val = _
  rw [h.core,pow_zero,inv_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
