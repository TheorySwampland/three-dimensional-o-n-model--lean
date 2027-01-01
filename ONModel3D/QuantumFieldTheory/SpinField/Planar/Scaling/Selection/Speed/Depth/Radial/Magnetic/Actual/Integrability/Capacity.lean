module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Radius
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Shorten the common time depth so that every intermediate
observation cube has exponential room. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Meet
open Weight (actual)
open Real (exp)
open scoped Classical Topology

variable {S R : ℕ → ℕ} {J w a : ℕ → ℝ} {l g : Filter ℕ}

def Fits (S : ℕ → ℕ) (s n : ℕ) : Prop :=
  ∀ i : ℤ, i.natAbs ≤ n → exp n ≤ 1+(S (move i s):ℝ)

def cap (S : ℕ → ℕ) (s : ℕ) := Nat.findGreatest (Fits S s) s

theorem fits (S : ℕ → ℕ) (s : ℕ) : Fits S s (cap S s) := by
  have h : Fits S s 0 := by
    intro i _
    rw [Nat.cast_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact Nat.findGreatest_spec (Nat.zero_le _) h

theorem roomy (hw : PositiveScale g w) (hj : Common g w J)
    (hl : ∀ᶠ s in g, exp (2*R s) ≤ 1+(S s:ℝ))
    (hb : ∀ T : ℕ, ∀ᶠ s in g, ∀ i : ℤ, i.natAbs ≤ depth w T s →
      depth w T s ≤ R (move i s)) :
    window w =o[g] fun s => (cap S s:ℝ) := by
  apply Geometry.depth_room hw
  intro T
  have hh := (hj.room.const_mul_left ((T:ℝ)+2)).bound one_pos
  filter_upwards [hb T,hj.within _ hl,hw.upper_depth T,hw.large,hj.nonneg,hh]
    with s hs ht hu hw hn hh
  rw [Real.norm_of_nonneg hn,one_mul] at hh
  have h₀ : depth w T s < reach (fun j => exp (2*R j) ≤ 1+(S j:ℝ)) s := by
    apply (Nat.cast_lt (α := ℝ)).mp
    linarith only [hu,hw,(le_abs_self _).trans hh,ht]
  refine Nat.le_findGreatest ((h₀.trans_le (reach_le_index _ _)).le) ?_
  intro i hi
  have hd : Nat.dist s (move i s) ≤ depth w T s := by unfold Nat.dist move; omega
  have hp : exp (2*R (move i s)) ≤ 1+(S (move i s):ℝ) :=
    inside (hd.trans_lt h₀)
  have hu := (Nat.cast_le (α := ℝ)).mpr (hs i hi)
  exact (Real.exp_le_exp.mpr (hu.trans (by linarith only [Nat.cast_nonneg (α := ℝ) (R (move i s))]))).trans hp

def shorten (S : ℕ → ℕ) (J : ℕ → ℝ) (s : ℕ) := min (J s) (cap S s:ℝ)

theorem shorten_le (S : ℕ → ℕ) (J : ℕ → ℝ) : shorten S J ≤ J := fun _ => min_le_left ..

theorem common (hj : Common g w J) (h : window w =o[g] fun s => (cap S s:ℝ)) :
    Common g w (shorten S J) := by
  refine ⟨hj.nonneg.mono fun s hs => le_min hs (Nat.cast_nonneg _),?_,fun P hp =>
    (hj.within P hp).mono fun s hs => (shorten_le S J s).trans hs⟩
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hj.room.bound hε,h.bound hε] with s hs ht
  unfold shorten
  rcases le_total (J s) (cap S s:ℝ) with hu | hu
  · rwa [min_eq_left hu]
  rwa [min_eq_right hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
