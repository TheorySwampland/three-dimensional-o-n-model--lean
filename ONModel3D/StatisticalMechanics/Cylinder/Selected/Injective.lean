module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import Mathlib.Tactic

/-! Injectivity on finite boxes well inside the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

open Typical (cast_inj cube mem_cube)

theorem identify {n : ℕ} {x y : Site} (ha : n ≤ a.val) (hb : n ≤ b.val) (hd : n ≤ d.val)
    (h : ∀ i, (y i - x i).natAbs < n)
    (he : High.box a b d x = High.box a b d y) : x = y := by
  funext i
  fin_cases i
  · exact cast_inj ((h 0).trans_le ha) (congrArg Prod.fst he)
  · exact cast_inj ((h 1).trans_le hb) (congrArg (fun t => t.2.1) he)
  · exact cast_inj ((h 2).trans_le hd) (congrArg (fun t => t.2.2) he)

theorem cube_inj {P k : ℕ} (h : Size P L a b d) (hk : k ≤ L.val) :
    Set.InjOn (High.box a b d) (cube k : Set Site) := by
  intro x hx y hy he
  apply identify h.la h.lb h.ld _ he
  intro i
  have := mem_cube.mp hx i
  have := mem_cube.mp hy i
  omega

theorem eventual_inj {ι : Type*} {l : Filter ι} {A B D : ι → ℕ+}
    (ha : Tendsto (fun i => (A i).val) l atTop) (hb : Tendsto (fun i => (B i).val) l atTop)
    (hd : Tendsto (fun i => (D i).val) l atTop) (S : Finset Site) :
    ∀ᶠ i in l, Set.InjOn (High.box (A i) (B i) (D i)) (S : Set Site) := by
  let m (i : ι) := min (A i).val (min (B i).val (D i).val)
  have hm : Tendsto m l atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [ha.eventually (eventually_ge_atTop n), hb.eventually (eventually_ge_atTop n),
      hd.eventually (eventually_ge_atTop n)] with i hi hj hk
    exact le_min hi (le_min hj hk)
  have he : ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ j, (y j - x j).natAbs < m i :=
    (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      eventually_all.mpr fun j => hm.eventually (eventually_gt_atTop _)
  exact he.mono fun i h _ hx _ hy => identify (min_le_left _ _) ((min_le_right _ _).trans
    (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) (h _ hx _ hy)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
