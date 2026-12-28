module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Approx

/-! Both Euler limits hold on one ensemble, uniformly over the
exterior readings on the selected tail. The signed transfer uses
opposite times at the two endpoints. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired

open Collision Filter
open FirstZero.Orbit (Cycle unitReading)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble)
open Collision.Coupled (time)
open Terminal.Matrix (flow)
open scoped Topology

variable {ν : Path} {z : UnitFn} {X : LatticeFamily} {μ : FieldLaw 2} {q : Cycle}
    {A : Evolution.Band} {S : Stack} {k : ℕ} {ε α γ β : ℝ}

theorem joint_euler_at {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ}
    (hs : FitsAt Q A S) (h : SelectedAt ν X z μ Γ q)
    (hQ : Flow.Ready q Q)
    (hx : Flow.RatesAt q ν z Γ (unitReading μ) false 0 α γ)
    (hy : Flow.RatesAt q ν z Γ (unitReading μ) true k α β) (d : ℕ) (v w : ℝ × ℝ) (T : ℝ)
    (ht : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ D : Ensemble, JointAt q.main Q A S D k d v w
      (fun p => Terminal.Matrix.euler 2 α (time p T) v n)
      (fun p => Terminal.Matrix.euler α 2 (time p (-T)) w n) (err n) := by
  obtain ⟨ex,hex,h₁⟩ := Paired.euler_at h hx Q hQ A (k+k+2+d) v T
  obtain ⟨ey,hey,h₂⟩ := Paired.euler_at h hy Q hQ A (2+d) w (-T)
  let C := Real.exp (2*|T|)*Evolution.size v
  refine ⟨fun n => 2*Evolution.size w*ex n + 2*C*|ey n|,?_,?_⟩
  · simpa only [abs_zero,mul_zero,add_zero] using
      (hex.const_mul (2*Evolution.size w)).add (hey.abs.const_mul (2*C))
  filter_upwards [h₁,h₂] with n hl hr
  have hm := mul_nonneg Q.capacity.1.le (abs_nonneg T)
  obtain ⟨Y,hY⟩ := hr S hs (by rw [abs_neg];linarith only [hm,ht])
  have he (R) (hR : R ∈ Y.support) := hl R (hY.fit R hR) (by
    rw [hY.spent R hR,abs_neg,← add_assoc]
    exact ht)
  choose! D hD using he
  exact ⟨Cloud.act D Y,compose_at hY hD (fun p => size_euler_le_at hx T v p n)⟩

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
    (eventually_all.mpr fun p => approx_at q.main h.along (hs.use_fits_at p) k d
      (tendsto_euler_at hx T v p) (tendsto_euler_at hy (-T) w p) (half_pos hε)))).exists
  obtain ⟨D,hh⟩ := hD
  refine ⟨D,hh.prob,hh.fit,fun p => ?_⟩
  filter_upwards [hh.bound p,ha p] with a h₁ h₂ P N hp hd
  exact (abs_sub_le _ _ _).trans ((add_le_add ((h₁ hp hd).trans hn)
    (h₂ hp hd)).trans_eq (add_halves _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired
