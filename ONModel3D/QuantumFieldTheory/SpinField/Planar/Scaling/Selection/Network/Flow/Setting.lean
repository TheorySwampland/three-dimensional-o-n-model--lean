module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Code
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Template
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Choosing units of the finite templates as powers of the period. Only
the common size of the unit and the truncation constant are chosen here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open Critical (Spacing)
open Mobius.Table (Inside Outside Kit tab)
open scoped Topology

/-- The parameters fixed before choosing the leg unit and the truncation
constant. -/
structure Setting (κ : Type) (a : ℝ := Mobius.Table.unit/4) (b : ℝ := Mobius.Table.unit/2) where
  period : ℝ
  period_gt : 1 < period
  long : ℕ
  long_pos : long ≠ 0
  protect : ℝ
  cost : ℝ
  cost_pos : 0 < cost
  dimension : ℝ
  inner : κ → Eliminate.Label a b →₀ ℝ
  outer : κ → Outside →₀ ℝ

namespace Setting

variable {κ : Type} {a b : ℝ} (z : Setting κ a b)

/-- The common leg unit of the templates. -/
def legUnit (l : ℕ) : Spacing :=
  ⟨(z.period^l)⁻¹,inv_pos.mpr (pow_pos (zero_lt_one.trans z.period_gt) _)⟩

theorem legUnit_tendsto : Tendsto (fun l => (z.legUnit l).val) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt z.period_gt)

theorem clear {p : Pattern} (hp : Function.Injective p.point) :
    ∀ᶠ l in atTop, p.Clear z.protect (z.legUnit l) := by
  have ht : Tendsto (fun l => 2*(z.protect * (z.legUnit l).val)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (z.legUnit_tendsto.const_mul z.protect).const_mul 2
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact .of_forall fun _ hh => absurd h hh
  · exact (ht.eventually_lt_const (Stress.Geometry.radius_pos (sub_ne_zero.mpr (hp.ne h)))).mono
      fun _ hh _ => hh

variable [Fintype κ]

def frame (l : ℕ) (K : ℝ) (hK : 0 ≤ K) : Frame κ where
  period := z.period
  period_gt := z.period_gt
  long := z.long
  long_pos := z.long_pos
  protect := z.protect
  cost := z.cost
  cost_pos := z.cost_pos
  ends := Ends.code z.inner z.outer z.dimension (z.legUnit l)
  bound := K
  bound_nonneg := hK

theorem prints (l : ℕ) {K : ℝ} (hK : 0 ≤ K) (k : Kit κ)
    (hi : ∀ j, k.inner j = tab (z.inner j)) (ho : ∀ j, k.outer j = tab (z.outer j)) :
    (z.frame l K hK).Prints z.dimension k := by
  constructor
  · intro j
    rw [hi]
    exact Ends.code_right z.inner z.outer _ _ j
  · intro j
    rw [ho]
    exact Ends.code_left z.inner z.outer _ _ j

theorem fit_annular (hb : b ≤ Mobius.Table.unit/2) (hA : 4096 ≤ z.protect) (hB : z.protect^2 < z.period^z.long)
    (hG : 4 * Real.exp 1 ≤ z.period^z.long) :
    ∀ᶠ l in atTop, ∀ K, ∀ hK : 0 ≤ K, Fit (z.frame l K hK) := by
  have ht : Tendsto (fun l => z.protect * (z.legUnit l).val) atTop (𝓝 0) := by
    simpa only [mul_zero] using z.legUnit_tendsto.const_mul z.protect
  filter_upwards [eventually_all.mpr (fun i =>
      z.clear (Ends.inward_injective z.inner z.outer i)),eventually_all.mpr (fun i =>
      z.clear (Ends.outward_injective z.inner z.outer i)),ht.eventually_lt_const (by norm_num :
        (0:ℝ) < 1/4)] with l hi ho ht K hK
  let e := (Fintype.equivFin (Ends.Slot z.inner z.outer)).symm
  exact ⟨hA,hB,hG,ht,fun i => hi (e i),fun i => ho (e i),fun i =>
    Ends.inward_low_of_bound _ _ hb (e i),fun i => Ends.outward_high _ _ (e i)⟩

theorem fit (z : Setting κ) (hA : 4096 ≤ z.protect) (hB : z.protect^2 < z.period^z.long)
    (hG : 4 * Real.exp 1 ≤ z.period^z.long) :
    ∀ᶠ l in atTop, ∀ K, ∀ hK : 0 ≤ K, Fit (z.frame l K hK) :=
  z.fit_annular le_rfl hA hB hG

theorem paid {l : ℕ} {N : Tuning κ} (h : Fit (z.frame l 0 le_rfl))
    (hs : (z.frame l 0 le_rfl).Soft N) :
    ∀ᶠ K : ℝ in atTop, ∀ hK : 0 ≤ K, (z.frame l K hK).Paid N K := by
  filter_upwards [h.paid hs] with K hP hK
  exact ⟨hP.bridge,hP.vacuum,hP.point,hP.probe,hP.outer,hP.long,hP.fine,hP.apart,hP.soft⟩

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
