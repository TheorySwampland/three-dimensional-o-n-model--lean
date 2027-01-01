module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Shorten
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Leave room for a full ancestry at every center of the
comparison interval. This only shortens the allowed depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Meet
open Weight (actual)
open Real (exp exp_pos)
open Integrability (shorten shorter common cap fits roomy)
open scoped Classical Topology

variable {R S : ℕ → ℕ} {J w a : ℕ → ℝ} {l g : Filter ℕ}

def ceiling (R : ℕ → ℕ) (s : ℕ) := ⌊exp (2*R s)⌋₊

theorem time_room (hw : PositiveScale g w) (hj : Common g w J)
    (hb : ∀ T : ℕ, ∀ᶠ s in g, ∀ i : ℤ, i.natAbs ≤ depth w T s →
      depth w T s ≤ R (move i s)) : Common g w (shorten (ceiling R) J) := by
  refine common hj (roomy hw hj (.of_forall fun s => ?_) hb)
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem cap_radius {s : ℕ} {i : ℤ} (h : i.natAbs ≤ cap (ceiling R) s) :
    (cap (ceiling R) s:ℝ) ≤ 2*R (move i s)+1 := by
  have ht := fits _ _ i h
  apply Real.exp_le_exp.mp
  rw [Real.exp_add]
  have hf : (ceiling R (move i s):ℝ) ≤ exp (2*R (move i s)) := Nat.floor_le (exp_pos _).le
  have he : 1 ≤ exp (2*R (move i s)) := Real.one_le_exp (by positivity)
  have hu : 2 ≤ exp 1 := by linarith only [Real.add_one_le_exp 1]
  exact ht.trans (by linarith only [he,hf,mul_le_mul_of_nonneg_left hu (exp_pos (2*R (move i s))).le])

def Room (g : Filter ℕ) (w J : ℕ → ℝ) (R : ℕ → ℕ) :=
  ∀ i : ℕ → ℤ, (fun s => (actual w J s:ℝ)) =o[g]
    (fun s => (R (Row.index w J s (i s)):ℝ))

theorem within_time (hw : PositiveScale g w) (hj : Common g w J)
    (h : J ≤ fun s => (cap (ceiling R) s:ℝ)) (hr : Tendsto R g atTop) :
    Room g w J R := by
  have ht := (Weight.separation hw hj.nonneg hj.room).2.2
  intro i
  refine ht.trans_isBigO (IsBigO.of_bound 3 ?_)
  have hi := (Row.index_limit hw hj le_rfl i)
  filter_upwards [hj.nonneg,ht.bound one_pos,
    (hr.comp hi).eventually_ge_atTop 1] with s hn he hl
  rw [Real.norm_of_nonneg hn,one_mul] at he
  rw [Real.norm_of_nonneg hn,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hs : actual w J s ≤ cap (ceiling R) s := Nat.cast_le.mp (((le_abs_self _).trans he).trans (h s))
  have hu : (cap (ceiling R) s:ℝ) ≤ 2*R (Row.index w J s (i s))+1 := by
    unfold Row.index
    split
    · exact cap_radius (by omega)
    simpa only [move,add_zero,Int.toNat_natCast] using
      cap_radius (R := R) (s := s) (i := 0) (by simp)
  have hm : 1 ≤ R (Row.index w J s (i s)) := hl
  exact (h s).trans (by linarith only [hu,(Nat.one_le_cast (α := ℝ)).mpr hm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
