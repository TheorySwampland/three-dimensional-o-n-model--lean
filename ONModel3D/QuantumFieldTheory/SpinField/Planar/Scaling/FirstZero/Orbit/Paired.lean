module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Absolute

/-! Both Euler limits hold on the same ensemble. Only the old stack
remains in the comparison, and the accuracy is uniform in the exterior
sites. The signed transfer uses opposite times at the two endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Collision.Coupled (useStack time use_fits_at)
open Collision.Ring (Stack)
open Collision.Evolution (Budget Band Ensemble Fits BudgetAt FitsAt)
open Terminal.Matrix (flow)
open scoped Topology

variable {ν : State} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
    {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack} {k : ℕ}
    {ε α γ β : ℝ}

theorem joint_at {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q) (hQ : Flow.Ready q Q)
    (hx : Flow.RatesAt q ν z Γ (unitReading μ) false 0 α γ)
    (hy : Flow.RatesAt q ν z Γ (unitReading μ) true k α β) (d : ℕ) (v w : ℝ × ℝ) (T : ℝ)
    (ht : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) (hε : 0 < ε) :
    ∃ D : Ensemble, JointAt q.main Q A S D k d v w
      (fun p => flow 2 α (time p T) v)
      (fun p => flow α 2 (time p (-T)) w) ε := by
  obtain ⟨err,herr,he⟩ := joint_euler_at hs h hQ hx hy d v w T ht
  obtain ⟨n,hD,hn,ha⟩ := (he.and ((herr.eventually_le_const (half_pos hε)).and
    (eventually_all.mpr fun p => approx_at q.main h.along (use_fits_at hs p) k d
      (tendsto_euler_at hx T v p) (tendsto_euler_at hy (-T) w p) (half_pos hε)))).exists
  obtain ⟨D,hh⟩ := hD
  refine ⟨D,hh.prob,hh.fit,fun p => ?_⟩
  filter_upwards [hh.bound p,ha p] with a h₁ h₂ P N hp hd
  exact (abs_sub_le _ _ _).trans ((add_le_add ((h₁ hp hd).trans hn)
    (h₂ hp hd)).trans_eq (add_halves _))

theorem joint (hs : Fits Q A S) (h : Selected ν X z μ Δ q)
    (hx : Flow.Rates q ν z Δ (unitReading μ) false 0 α γ)
    (hy : Flow.Rates q ν z Δ (unitReading μ) true k α β) (d : ℕ) (v w : ℝ × ℝ) (T : ℝ)
    (ht : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) (hε : 0 < ε) :
    ∃ D : Ensemble, Joint q.main Q A S D k d v w
      (fun p => flow 2 α (time p T) v)
      (fun p => flow α 2 (time p (-T)) w) ε := by
  obtain ⟨D,hD⟩ := joint_at hs.general h.general (Flow.ready_power q Q)
    hx.general hy.general d v w T ht hε
  exact ⟨D,hD.original⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
