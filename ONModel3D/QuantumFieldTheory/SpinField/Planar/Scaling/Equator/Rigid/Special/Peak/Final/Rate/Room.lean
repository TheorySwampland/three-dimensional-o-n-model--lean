module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the shell and the two Ward domains from an
ordered list of logarithmic scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

variable {T d f q x : ℝ} {w : Window}

namespace Scale

variable (a : Scale L T J M d f q m n x)
include a

theorem shell (hu : w.u ∈ Ioc (0:ℝ) 1) (hf : w.f = exp f) :
    Shell w (exp m) := by
  have hm : 0 ≤ m := by linarith only [a.deep,a.width]
  refine ⟨one_le_exp hm,hu.1,hu.2,?_⟩
  have he : 16 ≤ exp (16:ℝ) := by linarith only [add_one_le_exp (16:ℝ)]
  rw [hf]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith only [a.deep,a.width,a.base,a.sensor]

theorem room (hl : Growth B J₀ K L) (hf : w.f = exp f) :
    Boundary.Room w B (exp m) (exp d) (exp (8000000*d)) M := by
  have hm := one_le_two.trans (a.deep.trans a.width)
  have he : m ≤ f := by linarith only [hm,a.base,a.sensor]
  have hp := (zero_le_one.trans hm).trans he
  have hd : 0 ≤ d := by linarith only [hp,a.field]
  have hs : 4*w.f+exp m ≤ exp d := by
    rw [hf]
    have he' := exp_le_exp.mpr he
    have hh : 5 ≤ exp (5:ℝ) := by linarith only [add_one_le_exp (5:ℝ)]
    refine (show 4*exp f+exp m ≤ 5*exp f by linarith only [he']).trans
      ((mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_)
    rw [← exp_add,exp_le_exp]
    linarith only [hm,he,a.field]
  refine ⟨a.positive,hf.symm ▸ one_le_exp hp,hs,
    (hl.slope _ hm).trans (exp_le_exp.mpr ?_),?_,exp_le_exp.mpr ?_,?_⟩
  · linarith only [a.optical,a.sensor,hp,a.field]
  · rw [hf] at hs
    linarith only [hs,exp_le_exp.mpr he,exp_pos f]
  · linarith only [hd]
  have hh : 17 ≤ exp (17:ℝ) := by linarith only [add_one_le_exp (17:ℝ)]
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp (8000000*d)^3)).trans ?_
  rw [← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [hm,he,a.field,a.slow]

end Scale

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
