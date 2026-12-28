module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition

/-! Lifting a physical prefix to the graph with an erased ghost
preserves every holding integral and the residual physical radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open MeasureTheory NonGaussian.Bridge Thermal.Length.Weak
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S : Finset V) {t : ℝ} (ht : 0 ≤ t)

private theorem vac {r : Option V → ℝ} (hr : r none = 0) :
    vacuum (ghost g S ht) r = vacuum g (r ∘ some) := by
  have he : erase * r = r := by
    funext i
    cases i <;> simp [erase,hr]
  exact (congrArg (vacuum (ghost g S ht)) he.symm).trans (vacuum_erase g S ht r)

private theorem lift_run (F : (V → ℝ) → ℝ≥0∞) (v : V) (u : List V)
    {h : History (Option V)} {h' : History V} (ho : h 0 none = 0) (he : h 0 ∘ some = h' 0) :
    run (ghost g S ht) (some v) (u.map some)
      (fun l => F (l 0 ∘ some) * ENNReal.ofReal (vacuum (ghost g S ht) (l 0))) h =
    run g v u (fun l => F (l 0) * ENNReal.ofReal (vacuum g (l 0))) h' := by
  induction u generalizing h h' v with
  | nil => rw [List.map_nil, run_nil, run_nil, vac g S ht ho, he]
  | cons i u ih =>
    have hv : h 0 (some v) = h' 0 v := congrFun he v
    rw [List.map_cons,run_cons,run_cons,ghost_jump,hold,hold,hv]
    refine congrArg (_ * ·) (lintegral_congr fun a => ih i ?_ ?_)
    · simp [ho]
    funext y
    by_cases hy : y = v
    · subst y; simp
    simp [hy, show h 0 (some y) = h' 0 y from congrFun he y]

theorem lift_arrival (F : (V → ℝ) → ℝ≥0∞) (v j : V) (u : List V) :
    arrival (ghost g S ht) erase (some v) (some j) (u.map some) (fun l => F (l 0 ∘ some)) =
      arrival g 1 v j u (fun l => F (l 0)) := by
  have hv : vacuum (ghost g S ht) erase = vacuum g 1 := vac g S ht rfl
  rw [arrival,arrival,hv]
  have hm : u.map some ++ [some j] = (u ++ [j]).map some := by simp
  have ht' : ((u ++ [j]).map some).tail = (u ++ [j]).tail.map some := by cases u <;> rfl
  rw [hm, List.head?_map, ht']
  have ha : (u ++ [j]).head?.map some = some (some v) ↔ (u ++ [j]).head? = some v := by
    cases (u ++ [j]).head? <;> simp
  simp only [ha]
  split
  · exact congrArg (· / _) (lift_run g S ht F v _ rfl rfl)
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
