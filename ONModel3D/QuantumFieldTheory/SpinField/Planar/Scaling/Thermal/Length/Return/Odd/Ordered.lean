module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Ordered

/-! The capacity estimates and inter-layer geometry hold
simultaneously for a fixed finite stack on a given mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Filter NonGaussian
open Collision (UnitFn)
open Collision.Replica
open Collision.Ring (Gauge PlanAt Zone WithinAt leftUnit rightUnitAt leftUnit_pos rightUnitAt_pos
  cost fields spinUnit spinUnit_pos)
open Harmonic.Spatial (point)

variable {ν : Path} {z : UnitFn} {Γ : Gauge}

theorem edge_quarter {r : ℝ} (h : Control ν z Γ) (hr : 0 < r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ i j : Site,
      r/4 ≤ dist (Harmonic.Spatial.point n i) (Harmonic.Spatial.point n j) →
      Free.edge (ν n) i j ≤ leftUnit z n * rightUnitAt z Γ n r / 4 := by
  filter_upwards [h.edge (by positivity : 0 < r/4)] with n hn i j hij
  have hu := spinUnit_pos z n
  have he : spinUnit z n ^ 2 * (leftUnit z n * rightUnitAt z Γ n r / 4) =
      256 * Γ.rate r := by
    rw [rightUnitAt,leftUnit]
    field_simp
    ring
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hu),he]
  refine (hn i j hij).trans ?_
  linarith only [h.quarter hr,Γ.pos hr]

variable {K : Type} [Fintype K] [LinearOrder K]
  {C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ}

theorem ordered (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M) :
    ∀ᶠ n : ℕ in Γ.net,
      Layer.Ordered (ν n) |fields D z n t| (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (cost M t) T η ∧ Layer.Signed (fields D z n t) := by
  have hw : ∀ᶠ n : ℕ in Γ.net, ∀ j, WithinAt (ν n) z Γ M n (r j) (D j) (t j) :=
    eventually_all.mpr fun j => (hc.2 (hp.profile j)).mono fun _ hj => hj (t j)
  have he : ∀ᶠ n : ℕ in Γ.net, ∀ k, ∀ i j : Site, r k / 4 ≤ dist (point n i) (point n j) →
      Free.edge (ν n) i j ≤ leftUnit z n * rightUnitAt z Γ n (r k) / 4 :=
    eventually_all.mpr fun k => edge_quarter h (hp.profile k).pos
  filter_upwards [hw,he,(hp.active_region z).filter_mono Γ.late] with n hn hq hm
  refine ⟨{
    pos := fun j => abs_nonneg (fields D z n t j)
    ha := leftUnit_pos z n
    hb := fun j => rightUnitAt_pos z Γ n (hp.profile j).pos
    hm := fun j => mul_nonneg hc.1.le (abs_nonneg (t j))
    small := hp.small
    bound := hp.bound
    leak := hp.leak
    tiny := hp.tiny
    total := fun j => (hn j).total
    row := fun j => (hn j).row
    disjoint := ?_
    apart := ?_
    order := ?_ },fun j => (hn j).sign⟩
  · intro j k hjk i hi
    by_contra hk
    have hd := hp.apart j k hjk _ (hm j i hi) _ (hm k i hk)
    rw [dist_self] at hd
    exact (by linarith only [(hp.profile k).pos] : 0 < r k / 4).not_ge hd
  · intro j k hjk i l hi hl
    exact hq k i l (hp.apart j k hjk _ (hm j i hi) _ (hm k l hl))
  · intro j k hjk
    rw [rightUnitAt,rightUnitAt,mul_left_comm η]
    exact mul_le_mul_of_nonneg_left (hp.order j k hjk) (leftUnit_pos z n).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
