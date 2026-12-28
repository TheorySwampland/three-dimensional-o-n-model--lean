module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror

/-! The wall separates all active sites from their reflected
partners. Both ordered copies at a given resolution use the
edge of the free state at that resolution. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Filter NonGaussian Collision Collision.Replica
open Collision.Replica.Free (Legs mirrorLegs)
open Collision.Ring (Gauge PlanAt Zone leftUnit rightUnitAt leftUnit_pos rightUnitAt_pos
  fields Wall)
open Harmonic.Spatial (point unit unit_zero)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : Path} {z : UnitFn}
    {Γ : Gauge} {C M T η δ : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {w : Wall}

theorem across (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in Γ.net, Layer.Across (ν n) w.axis (w.height n) |fields D z n t|
      (leftUnit z n) (fun j => rightUnitAt z Γ n (r j)) := by
  have he : ∀ᶠ n : ℕ in Γ.net, ∀ k, ∀ i j : Site, r k / 4 ≤ dist (point n i) (point n j) →
      Collision.Replica.Free.edge (ν n) i j ≤ leftUnit z n * rightUnitAt z Γ n (r k) / 4 :=
    eventually_all.mpr fun k => edge_quarter h (hp.profile k).pos
  filter_upwards [he,(hp.active_gap z hw).filter_mono Γ.late] with n hn hm
  have hd (j k : K) (x y : Site) (hx : |fields D z n t| j x ≠ 0)
      (hy : |fields D z n t| k y ≠ 0) :
      r k / 4 ≤ dist (point n (w.flip n x)) (point n y) := by
    refine le_trans ?_ (w.dist_cross n x y)
    linarith only [(hm j x hx).1,(hm k y hy).2,(hp.profile k).pos]
  refine ⟨?_,fun j k x y hx hy => hn k _ _ (hd j k x y hx hy)⟩
  intro j k x hx
  by_contra hy
  have hh := hd j k x (w.flip n x) hx hy
  rw [dist_self] at hh
  exact (div_pos (hp.profile k).pos (by norm_num : (0:ℝ) < 4)).not_ge hh

theorem twin_access (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hw : w.shelters r D) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, w.Clear n r D δ P N →
      Layer.Access (ν n) |Layer.twin w.axis (w.height n) (fields D z n t)|
        (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (fun _ => leftUnit z n) (fun _ => rightUnitAt z Γ n δ)
        (mirrorLegs w.axis (w.height n) N ++ P) (mirrorLegs w.axis (w.height n) P ++ N) := by
  have hr : ∀ᶠ n : ℕ in Γ.net, ∀ j, ∀ x y : Site, r j / 4 ≤ dist (point n x) (point n y) →
      Collision.Replica.Free.edge (ν n) x y ≤ leftUnit z n * rightUnitAt z Γ n (r j) / 4 :=
    eventually_all.mpr fun j => edge_quarter h (hp.profile j).pos
  filter_upwards [hr, edge_quarter h hδ, (hp.active_region z).filter_mono Γ.late,
    ((unit_zero tendsto_id).eventually_le_const (half_pos hδ)).filter_mono Γ.late]
    with n hr' hδ' ha hn P N he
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
    hb := fun _ => rightUnitAt_pos z Γ n hδ
    left := ?_
    right := ?_
    plain := ?_ }
  · intro i hi j
    have hd := he.twin_away hw (fun l => (hp.profile l).pos) hδ hn ha hN hP i hi j
    exact ⟨hz i.2 j hd, fun y hy => hr' j _ _ ((le_max_right _ _).trans (hd y hy))⟩
  · intro i hi j
    have hd := he.twin_away hw (fun l => (hp.profile l).pos) hδ hn ha hP hN i hi j
    rw [mul_comm (rightUnitAt z Γ n δ)]
    exact ⟨hz i.2 j hd, fun y hy => hδ' _ _ ((le_max_left _ _).trans (hd y hy))⟩
  · intro i hi j hj hij
    have hd := he.twin_plain (hn.trans (half_le_self hδ.le)) i hi j hj hij
    exact hδ' _ _ ((by linarith only [hδ] : δ / 4 ≤ δ).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
