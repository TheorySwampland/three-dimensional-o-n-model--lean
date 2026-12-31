module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mesh consists of actual sensor and mother issues. Repeated
issues of one mother are separated by the stage rank, distinct
mothers by their slot or by their size. -/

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

def rankOf (R : ℕ) (mask : Issue L n → Prop) (t : Issue L n) :=
  number R (priority mask t) (L.slot (source t))

theorem apart_of_rank (hm : 0 < m) (hi : f t ≠ f u)
    (hs : size m ℓ N (L.level (source (f t))) = size m ℓ N (L.level (source (f u))))
    (hr : rankOf R mask (f t) = rankOf R mask (f u)) :
    40*R*(size m ℓ N (L.level (source (f t))) + size m ℓ N (L.level (source (f u)))) <
      dist (point L ℓ N (source (f t))) (point L ℓ N (source (f u))) := by
  obtain ⟨h₁,h₂⟩ := packed hr
  have hn : L.slot (source (f t)) ≠ L.slot (source (f u)) :=
    fun h => hi (determined (L.slot_unique ((size_strict hm).injective hs) h) (priority_eq h₁))
  unfold point
  rw [hs]
  exact color_apart hn h₂ (size_pos ..)

def tasks (f : T ↪ Issue L n) (mask : Issue L n → Prop) (ℓ N : ℕ)
    (hm : 0 < m) (hR : 0 < R) : Mesh T R (ranks n R) where
  center i := point L ℓ N (source (f i))
  side i := size m ℓ N (L.level (source (f i)))
  rank i := rankOf R mask (f i)
  large := Nat.one_le_cast.mpr hR
  positive _ := size_pos ..
  bound _ := bounded _ _ _ _
  gap _ _ h := size_ratio hm ((size_strict hm).lt_iff_lt.mp h)
  same _ _ h := apart_of_rank hm (f.injective.ne h)

def scaled (f : T ↪ Issue L n) (mask : Issue L n → Prop) (ℓ N : ℕ)
    (hm : 0 < m) (hR : 0 < R) (hr : r₀ ≤ R) :
    ScaleMap (tasks f mask ℓ N hm hR) (tick m ℓ N) r₀ where
  loc := axis (tick m ℓ N)
  x i := L.position ℓ (source (f i))
  radius i := 2*R*stride m ℓ (L.level (source (f i)))
  positive := tick_pos ..
  metric := axis_dist (tick_pos ..)
  center _ := point_eq ..
  ample i := hr.trans ((show R ≤ 2*R by omega).trans
    (Nat.le_mul_of_pos_right _ (stride_pos ..)))
  near i := by
    change 2*((R:ℝ)*size m ℓ N _) ≤ _
    unfold size
    push_cast
    exact le_of_eq (by ring)
  far i := by
    change _ ≤ 3*((R:ℝ)*size m ℓ N _)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) R)
      (size_pos m ℓ N (L.level (source (f i)))).le
    unfold size at he ⊢
    push_cast
    linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
