module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pass from matched kernels and a moving window to a single endpoint discrepancy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

open Peak (Sample)
variable {s₀ : Scene hν hS hp} {r : Rates} {z : Sample} {γ δ C₀ : ℝ}

theorem adjacent {F G : Frame} {w w' : Window} {n m c : ℝ} (h : Seam.Matched F G w w' m)
    (hf : Joint F w σ) (hg : Joint G w' σ)
    (hs : Small G w' n σ K) (hl : Large G w' n σ H)
    (hk : 0 ≤ K) (hh : 0 ≤ H)
    (hk' : Seam.Size (m/1000) K) (hh' : Seam.Size (m/1000) H)
    (hm : 100000 ≤ m) (hn : n ∈ Icc (99/100*m) (101/100*m))
    (hc : c ≤ m/1000) (hσ : σ ∈ Peak.Exchange.band c) :
    |(Seam.P F w 1 σ + Seam.B F w m 1 σ) -
      (Seam.P G w' 0 σ + Seam.B G w' n 0 σ)| ≤ (1+2*mass)*exp (-(2*c)) := by
  have hp (a : ℝ) (ha : c ≤ a) : σ ∈ Icc (exp (-a)) (exp a) :=
    ⟨(exp_le_exp.mpr (neg_le_neg ha)).trans hσ.1,hσ.2.trans (exp_le_exp.mpr ha)⟩
  have hb : Band m n σ :=
    ⟨by linarith only [hm],hn,hp _ (by linarith only [hm,hc])⟩
  have ht := h σ (hp m (by linarith only [hm,hc])) 0
    ⟨le_rfl,by linarith only [hm]⟩
  have h₀ := ht.1
  rw [zero_add] at h₀
  have h₁ := difference h hb hf hg hk hh (cheap hm (hp _ hc) hk' hh') hs hl
  rw [add_sub_add_comm,add_mul,one_mul,mul_right_comm (2:ℝ) mass]
  refine (abs_add_le ..).trans (add_le_add (h₀.trans
    (exp_le_exp.mpr (by linarith only [hm,hc]))) ?_)
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hm,hc])) two_pos.le) mass_nonneg)

def Limit (s₀ : Scene hν hS hp) (r : Rates) (M K H : ℝ) :=
  100 ≤ M ∧ 100000 ≤ r.b_x*M ∧
    K*(s₀.R.K+2) ≤ exp (r.b_x*M/1000) ∧ H*(s₀.R.K+2) ≤ exp (r.b_x*M/1000)

theorem late (s₀ : Scene hν hS hp) (hx : 0 < r.b_x) (K H : ℝ) :
    s₀.Late fun z => Limit s₀ r (s₀.depth z.L z.R z.j) K H := by
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop hx
  have hu := tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ) < 1000))
  exact Seam.eventual_depth s₀ ((eventually_ge_atTop _).and ((ht.eventually_ge_atTop _).and
    ((hu.eventually_ge_atTop _).and (hu.eventually_ge_atTop _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
