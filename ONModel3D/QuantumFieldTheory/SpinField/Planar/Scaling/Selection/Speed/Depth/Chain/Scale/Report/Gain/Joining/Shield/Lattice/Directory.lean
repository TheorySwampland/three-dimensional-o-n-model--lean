module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Task
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Renewal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge a task to one distinct ancestor per level. The archive
contains the physical cells themselves, so a price count controls
the same indices as the likelihood comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}
open Layer (ScaleMap)
variable {T : Type} {f : T ↪ Issue L n} {mask : Issue L n → Prop}
    {r₀ : ℕ} {t u : T}
variable {m₀ : ℕ} {α δ β : ℝ}

def directory (L : Layout m) (ℓ N : ℕ) (hm : 0 < m) : Archive L.Index where
  center := point L ℓ N
  side i := size m ℓ N (L.level i)
  positive _ := size_pos ..
  distinct i j t hi hj hd he := by
    rcases lt_trichotomy (L.level i) (L.level j) with h|h|h
    · linarith only [(abs_le.mp he).1,size_ratio (ℓ := ℓ) (N := N) hm h,hi,size_pos m ℓ N (L.level i)]
    · by_contra hn
      linarith only [same_pos (ℓ := ℓ) (N := N) h hn,hi,hd,size_pos m ℓ N (L.level i)]
    linarith only [(abs_le.mp he).2,size_ratio (ℓ := ℓ) (N := N) hm h,hj,size_pos m ℓ N (L.level j)]

def epoch (N : ℕ) (i : L.Index) := N+1 - L.level i

def capAt (m ℓ N R b : ℕ) := 2*(R:ℝ)*size m ℓ N (min N (N+1-b))

theorem cap_zero (m ℓ N R : ℕ) : capAt m ℓ N R 0 = 2*R := by
  rw [capAt,Nat.sub_zero,min_eq_left (Nat.le_succ _),size_self,mul_one]

theorem cap_home (h : L.level i ≤ N) :
    capAt m ℓ N R (epoch N i) = 2*((R:ℝ)*size m ℓ N (L.level i)) := by
  unfold capAt epoch
  rw [show min N (N+1-(N+1-L.level i)) = L.level i by omega,mul_assoc]

def Raised (f : T ↪ Issue L n) (ℓ N : ℕ) : Prop :=
  ∀ t a, L.level (source (f t)) ≤ a → a ≤ N →
    ∃ j : L.Index, L.level j = a ∧ dist (point L ℓ N (source (f t))) (point L ℓ N j) ≤ size m ℓ N a

def folder (c : Choice R (ranks n R) m₀ α δ β) (hm : 0 < m)
    (ha : Raised f ℓ N) (mask : Issue L n → Prop) :
    Folder (tasks f mask ℓ N hm c.large) (directory L ℓ N hm)
      (1/span R (ranks n R) m₀) (ratio (ranks n R) (R^2) m₀) where
  level t := epoch N (source (f t))
  height := capAt m ℓ N R
  lower := one_div_pos.mpr (zero_lt_one.trans_le c.big)
  upper := div_le_self zero_le_one c.big
  wide := ratio_large _ _ _
  branch b t := by
    let i := source (f t)
    let M := tasks f mask ℓ N hm c.large
    have h (j : Fin (epoch N i - b)) :=
      ha t (L.level i+j.val) (Nat.le_add_right _ _) (by
        have hj := j.isLt
        unfold epoch at hj
        omega)
    choose g hg he using h
    refine ⟨g,fun x y hxy => Fin.ext (Nat.add_left_cancel
      ((hg x).symm.trans ((congrArg L.level hxy).trans (hg y)))),fun j => ?_⟩
    have hj := j.isLt
    change j.val < epoch N i - b at hj
    unfold epoch at hj
    change 1/span R (ranks n R) m₀ * M.radius t ≤ size m ℓ N (L.level (g j)) ∧
      size m ℓ N (L.level (g j)) ≤ capAt m ℓ N R b ∧
      dist (point L ℓ N i) (point L ℓ N (g j)) ≤ 60*M.radius t + size m ℓ N (L.level (g j))
    rw [hg j]
    refine ⟨?_,?_,(he j).trans (le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (M.balls.positive t).le))⟩
    · have hs := M.span_le m₀ t
      have hp := le_mul_of_one_le_right (M.balls.positive t).le
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 256) (n := m₀+1))
      rw [one_div,inv_mul_le_iff₀ (zero_lt_one.trans_le c.big)]
      exact (hp.trans hs).trans (mul_le_mul_of_nonneg_left
        ((size_strict hm).monotone (Nat.le_add_right _ _)) (zero_le_one.trans c.big))
    unfold capAt
    exact ((size_strict hm).monotone (show L.level i + j.val ≤ min N (N+1-b) by omega)).trans
      (le_mul_of_one_le_left (size_pos ..).le (by
        linarith only [show 1 ≤ (R:ℝ) from Nat.one_le_cast.mpr c.large]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
