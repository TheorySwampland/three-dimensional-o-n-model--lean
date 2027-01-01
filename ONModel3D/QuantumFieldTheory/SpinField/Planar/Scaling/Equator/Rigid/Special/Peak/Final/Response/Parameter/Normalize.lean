module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Line
import Mathlib.Tactic.Positivity

/-! For every fixed order, a common derivative bound follows from the
normalized numerator estimate, uniformly over all accepted directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}


def Diagonal (w : Window) (L : ℝ) (c x : Point 2) (b : State w)
    (R : State w → ℝ) (n : ℕ) (C : ℝ) :=
  ∀ d, Accept w L c x d →
    |iteratedDeriv n (fun t : ℝ => R (b+(t/2) • d)) 0| ≤ C

theorem diagonal (n : ℕ) (hn : 0 < n) (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ {w : Window} {L : ℝ} {c x : Point 2} {b : State w}
      {R : State w → ℝ} {F : Frame} {C : ℝ}, Arcs w L c x b R F K p C →
        Diagonal w L c x b R n (H*C) := by
  obtain ⟨H,hH,h⟩ := Difference.ratio n hp hK
  refine ⟨H,hH,?_⟩
  intro w L c x b R F C hr d hd
  have hz : partition F (input w b) (input w d) 0 = 1 := by
    rw [partition,zero_div,affine,zero_smul,add_zero,div_self (pow_ne_zero _ hr.base.ne')]
  have hc : ContDiff ℝ n (inc R b d) :=
    ((hr.smooth.of_le (by simp)).comp (contDiff_const.add
      ((contDiff_id.div_const (2:ℝ)).smul contDiff_const))).sub contDiff_const
  have hh := h hr.nonneg (hr.mass d hd) hz (hr.control d hd) hc
  rw [show inc R b d = fun t : ℝ => -R b + R (b+(t/2) • d) from
    funext (fun t => sub_eq_neg_add ..),iteratedDeriv_const_add hn] at hh
  exact hh

theorem Diagonal.mixed {R : State w → ℝ} (h : Diagonal w L c x b R n C)
    (hr : ContDiff ℝ ∞ R) (v u : Fin n → State w) (s : ℝ)
    (hv : ∀ j k : Finset (Fin n), Accept w L c x (∑ i ∈ k, j.piecewise v u i)) :
    |iteratedFDeriv ℝ n R b (fun i => s • (v i - u i))| ≤
      |s|^n * (2^n * (2^n * (2^n*C))) := by
  refine (Polar.scalar (iteratedFDeriv ℝ n R b) (v-u) s).trans_le ?_
  exact mul_le_mul_of_nonneg_left (Polar.price_signed hr b v u
    (fun j k => h _ (hv j k))) (by positivity)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
