module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Visit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrarily small loss in the reference logarithm gives an
arbitrarily small power of the radius on the moving angular chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

def ChartReference (u : Ultrafilter ℕ) (F : ℕ → Frame) (w : ℕ → Window)
    (a τ σ : ℕ → ℝ) (n ε D : ℝ) : Prop :=
  ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x,
    Cap.window n (atPoint (σ i) x) ≠ 0 →
    ∀ R ∈ Icc (1:ℝ) (4*(w i).L), ∀ y : Point 2, ‖y‖ ≤ R →
      |(F i).coefficient 1 (lengthLog (τ i) (σ i) x v y) / a i| ≤ D*R^ε

theorem Units.log_radius (h : Units t s x v K) (hr : 1 ≤ R) (hy : ‖y‖ ≤ R) :
    |lengthLog t s x v y| ≤ log (lengthCost K)+2*log 2 + 2*log R := by
  have he := log_le_log (by positivity : 0 < 1+‖y‖)
    (by linarith only [hr,hy] : 1+‖y‖ ≤ 2*R)
  rw [log_mul two_pos.ne' (zero_lt_one.trans_le hr).ne'] at he
  linarith only [h.logarithm y,he]

theorem reference_of_shift (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (H : WindowBound n)
    {m : ℕ → ℝ} (hm : Tendsto m u atTop) (hd : d ∈ Icc (0:ℝ) (1/8))
    (hw : ∀ i, (w i).L = exp (d*m i)) (ha : ∀ i, 0 < a i)
    (hε : 0 < ε) (hc : 0 < C)
    (he : ∀ᶠ i in u, ∀ l, |l| ≤ m i/2 →
      |(F i).coefficient 1 l| ≤ C * a i * exp (2*(ε/4)*|l|)) :
    ∃ D > (0:ℝ), ChartReference u F w a τ σ n ε D := by
  obtain ⟨K,_,hk⟩ := units hu ht hs hp H
  let c := log (lengthCost K)+2*log 2
  refine ⟨C * exp (2*(ε/4)*c),by positivity,?_⟩
  filter_upwards [hk,hm.eventually_ge_atTop 0,he,
    hm.eventually_ge_atTop (4*(log (lengthCost K)+2*log 5))]
    with i hi hi' hi'' hj v hv x hx R hR y hy
  have h := hi v hv x hx
  have hw' := hy.trans hR.2
  rw [hw] at hw'
  have hl := h.in_window hj hi' hd.1 (by linarith only [hd.2]) hw'
  rw [abs_div,abs_of_pos (ha i),div_le_iff₀ (ha i)]
  refine (hi'' _ hl).trans ?_
  have hb := mul_le_mul_of_nonneg_left (h.log_radius hR.1 hy)
    (by positivity : 0 ≤ 2*(ε/4))
  have ht' := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (mul_pos hc (ha i)).le
  rw [show 2*(ε/4)*(log (lengthCost K)+2*log 2+2*log R) =
      2*(ε/4)*c + log R*ε by unfold c; ring,exp_add,← rpow_def_of_pos (zero_lt_one.trans_le hR.1)] at ht'
  exact ht'.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
