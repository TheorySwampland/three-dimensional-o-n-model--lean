module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Position

/-! A sheltered plan stays on one side of the lattice wall. The gap on
the reflected side absorbs the rounding error in the wall height, leaving
the radius of the target layer available for the edge estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Harmonic.Spatial (point unit unit_zero)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Γ : Gauge} {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {w : Wall}

theorem PlanAt.active_gap (hp : PlanAt Γ C M T η r D t) (z : UnitFn) (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in atTop, ∀ j x, |fields D z n t| j x ≠ 0 →
      unit n ≤ w.gap (point n x) ∧ r j / 3 ≤ w.gap (point n x) := by
  have hu : ∀ᶠ n : ℕ in atTop, ∀ j, unit n ≤ r j / 3 :=
    eventually_all.mpr fun j => (unit_zero tendsto_id).eventually_le_const
      (div_pos (hp.profile j).pos (by norm_num))
  filter_upwards [hu,hp.active_region z] with n hn hm j x hx
  have hg := hw j _ (hm j x hx)
  exact ⟨(hn j).trans hg,hg⟩

theorem PlanAt.across (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in Γ.net, Layer.Across ν w.axis (w.height n) |fields D z n t|
      (leftUnit z n) (fun j => rightUnitAt z Γ n (r j)) := by
  have he : ∀ᶠ n : ℕ in Γ.net, ∀ k, ∀ i j : Site, r k / 4 ≤ dist (point n i) (point n j) →
      Free.edge ν i j ≤ leftUnit z n * rightUnitAt z Γ n (r k) / 4 :=
    eventually_all.mpr fun k => h.edge_quarter (hp.profile k).pos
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

theorem PlanAt.support_side (hp : PlanAt Γ C M T η r D t) (z : UnitFn) (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset K,
      ((Layer.total (fields D z n t) s).support : Set Site) ⊆
        side w.axis (w.height n) w.above := by
  filter_upwards [hp.active_gap z hw] with n hn s x hx
  have ht := Finsupp.mem_support_iff.mp hx
  rw [Layer.total_apply] at ht
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact w.mem_side (hn j x (abs_ne_zero.mpr hj)).1

theorem Plan.active_gap (hp : Plan Δ C M T η r D t) (z : UnitFn) (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in atTop, ∀ j x, |fields D z n t| j x ≠ 0 →
      unit n ≤ w.gap (point n x) ∧ r j / 3 ≤ w.gap (point n x) :=
  hp.general.active_gap z hw

theorem Plan.across (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in atTop, Layer.Across ν w.axis (w.height n) |fields D z n t|
      (leftUnit z n) (fun j => rightUnit z Δ n (r j)) :=
  hp.general.across (h.control hg) hw

theorem Plan.support_side (hp : Plan Δ C M T η r D t) (z : UnitFn) (hw : w.shelters r D) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Finset K,
      ((Layer.total (fields D z n t) s).support : Set Site) ⊆
        side w.axis (w.height n) w.above :=
  hp.general.support_side z hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
