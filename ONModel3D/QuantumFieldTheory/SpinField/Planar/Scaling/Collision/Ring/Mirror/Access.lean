module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Access.Geometry

/-! The external labels and their reflected partners stay clear of
all active sites of the doubled layers. The required mesh size only
depends on the plan and the fixed separation of the exterior words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Free (Legs mirrorLegs)
open Harmonic.Spatial (point unit unit_zero)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Δ C M T η δ : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {w : Wall}

theorem Plan.twin_access (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, w.Clear n r D δ P N →
      Layer.Access ν |Layer.twin w.axis (w.height n) (fields D z n t)|
        (leftUnit z n) (fun j => rightUnit z Δ n (r j))
        (fun _ => leftUnit z n) (fun _ => rightUnit z Δ n δ)
        (mirrorLegs w.axis (w.height n) N ++ P) (mirrorLegs w.axis (w.height n) P ++ N) := by
  have hr : ∀ᶠ n : ℕ in atTop, ∀ j, ∀ x y : Site, r j / 4 ≤ dist (point n x) (point n y) →
      Free.edge ν x y ≤ leftUnit z n * rightUnit z Δ n (r j) / 4 :=
    eventually_all.mpr fun j => edge_quarter h hg (hp.profile j).pos
  filter_upwards [hr, edge_quarter h hg hδ, hp.active_region z,
    (unit_zero tendsto_id).eventually_le_const (half_pos hδ)] with n hr' hδ' ha hn P N he
  have hP (a) (ha : a ∈ P) : a ∈ P ++ N := List.mem_append_left _ ha
  have hN (a) (ha : a ∈ N) : a ∈ P ++ N := List.mem_append_right _ ha
  let f := |Layer.twin w.axis (w.height n) (fields D z n t)|
  have hz (x : Site) (j : K)
      (hd : ∀ y, f j y ≠ 0 → max (δ / 4) (r j / 4) ≤ dist (point n x) (point n y)) :
      f j x = 0 := by
    by_contra hx
    have hu := (le_max_left _ _).trans (hd x hx)
    rw [dist_self] at hu
    exact (div_pos hδ (by norm_num : (0 : ℝ) < 4)).not_ge hu
  refine {
    ha := fun _ => leftUnit_pos z n
    hb := fun _ => rightUnit_pos z Δ n hδ
    left := ?_
    right := ?_
    plain := ?_ }
  · intro i hi j
    have hd := he.twin_away hw (fun l => (hp.profile l).pos) hδ hn ha hN hP i hi j
    exact ⟨hz i.2 j hd, fun y hy => hr' j _ _ ((le_max_right _ _).trans (hd y hy))⟩
  · intro i hi j
    have hd := he.twin_away hw (fun l => (hp.profile l).pos) hδ hn ha hP hN i hi j
    rw [mul_comm (rightUnit z Δ n δ)]
    exact ⟨hz i.2 j hd, fun y hy => hδ' _ _ ((le_max_left _ _).trans (hd y hy))⟩
  · intro i hi j hj hij
    have hd := he.twin_plain (hn.trans (half_le_self hδ.le)) i hi j hj hij
    exact hδ' _ _ ((by linarith only [hδ] : δ / 4 ≤ δ).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
