module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
import Mathlib.Tactic.Linarith

/-! An intermediate clipping radius is separated from the microscopic and macroscopic support circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Cell (envelope chartRadius)
open Refined.Dyadic (Original Spaced step)
open scoped Topology Classical

variable {C R h s κ t B γ : ℝ} {p : ℂ} {n j k : ℕ} {U A E F : Set ℂ}
    {K J : Finset (ℂ × ℝ)} {i : ℂ × ℝ}

structure Window (C h R : ℝ) (p : ℂ) (κ : ℝ) : Prop where
  one : 1 ≤ C
  pos : 0 < h
  size : R ∈ Ioc (0:ℝ) (1/100)
  thin : R^4 ≤ h^3
  room : C*h ≤ R/2
  small : 2*C*R ≤ 1
  center : ‖p‖ ≤ 3
  ratio : κ ∈ Ioo (1:ℝ) 2

structure Good (K : Finset (ℂ × ℝ)) (n : ℕ) (C R : ℝ) : Prop where
  count : K.card ≤ n
  clear : Bridge.Clear K R
  bounds : ∀ i ∈ K, ‖i.1‖ ≤ C ∧ i.2 ≤ C

theorem Good.insert (h : Good K n C R) (hc : ‖i.1‖ ≤ C)
    (hr : i.2 ∈ Icc (R^4) C)
    (hg : ∀ j ∈ K, R^4 ≤ |i.2-j.2|) : Good (insert i K) (n+1) C R := by
  have aux (j : ℂ × ℝ) (hj : j ∈ K) : R^4 ≤ dist i j := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_of_le_right (hg j hj)
  refine ⟨(Finset.card_insert_le ..).trans (Nat.succ_le_succ h.count),⟨?_,?_⟩,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hr.1
    exact h.clear.1 j hj
  · intro j hj l hl hd
    rcases Finset.mem_insert.mp hj with rfl|hjK
    · rcases Finset.mem_insert.mp hl with rfl|hl
      · exact (hd rfl).elim
      exact aux _ hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact (aux _ hjK).trans_eq (dist_comm ..)
    exact h.clear.2 j hjK l hl hd
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact ⟨hc,hr.2⟩
  exact h.bounds j hj

namespace Window

variable (w : Window C h R p κ)
include w

theorem gap (d : ℝ) (hd : d ≤ C*h ∨ 1 ≤ C*d) :
    R^4 ≤ |R-d| := by
  have hp := w.size.1
  have hh := pow_le_pow_left₀ hp.le w.size.2 3
  have hu : R^4 ≤ R/2 := by
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,hp]
  rcases hd with hd|hd
  · exact hu.trans ((by linarith only [hd,w.room] : R/2 ≤ R-d).trans (le_abs_self _))
  have hm : 2*R ≤ d := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le w.one)
    linarith only [w.small,hd]
  rw [abs_sub_comm]
  exact hu.trans ((by linarith only [hm,hp] : R/2 ≤ d-R).trans (le_abs_self _))

theorem inside : Cap.Window κ (ball p R) := by
  refine ⟨isOpen_ball,fun z hz => ?_,Transverse.Circles.ball _ w.size.1⟩
  rw [envelope,mem_ball_zero_iff]
  have hh := mem_ball.mp hz
  rw [dist_eq_norm] at hh
  linarith only [hh,w.size.2,w.center,Cell.chart_large w.ratio,norm_le_norm_sub_add z p]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
