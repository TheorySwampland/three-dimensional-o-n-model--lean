module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Gauge.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Ordered.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone.Dose

/-! A finite continuum plan gives an ordered family on all sufficiently
fine meshes. Nonzero dose sites in different layers are separated by the
ambient regions, so the bounds between rings are independent of their
individual masses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter NonGaussian Replica
open Harmonic.Spatial (point)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Γ : Gauge} {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ}

theorem PlanAt.active_region (hp : PlanAt Γ C M T η r D t) (z : UnitFn) :
    ∀ᶠ n : ℕ in atTop, ∀ j i, |fields D z n t| j i ≠ 0 → point n i ∈ (D j).region := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [(D j).in_region (hp.profile j).width] with n hn i hi
  refine hn i ((D j).dose_support_subset z n (t j) (Finsupp.mem_support_iff.mpr ?_))
  intro he
  exact hi (show |(D j).dose z n (t j) i| = 0 by rw [he,abs_zero])

theorem PlanAt.ordered (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M) :
    ∀ᶠ n : ℕ in Γ.net,
      Layer.Ordered ν |fields D z n t| (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
        (cost M t) T η ∧ Layer.Signed (fields D z n t) := by
  have hw : ∀ᶠ n : ℕ in Γ.net, ∀ j, WithinAt ν z Γ M n (r j) (D j) (t j) :=
    eventually_all.mpr fun j => (hc.2 (hp.profile j)).mono fun _ hj => hj (t j)
  have he : ∀ᶠ n : ℕ in Γ.net, ∀ k, ∀ i j : Site, r k / 4 ≤ dist (point n i) (point n j) →
      Free.edge ν i j ≤ leftUnit z n * rightUnitAt z Γ n (r k) / 4 :=
    eventually_all.mpr fun k => h.edge_quarter (hp.profile k).pos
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

theorem Plan.active_region (hp : Plan Δ C M T η r D t) (z : UnitFn) :
    ∀ᶠ n : ℕ in atTop, ∀ j i, |fields D z n t| j i ≠ 0 → point n i ∈ (D j).region :=
  hp.general.active_region z

theorem Plan.ordered (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M) :
    ∀ᶠ n : ℕ in atTop,
      Layer.Ordered ν |fields D z n t| (leftUnit z n) (fun j => rightUnit z Δ n (r j))
        (cost M t) T η ∧ Layer.Signed (fields D z n t) :=
  hp.general.ordered (h.control hg) hc.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
