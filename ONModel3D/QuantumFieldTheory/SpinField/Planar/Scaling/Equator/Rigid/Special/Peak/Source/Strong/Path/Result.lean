module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path.Whole
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Real affine paths from the same inner cutoff to each
spherical density at zero chart position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem cut_zero cut_one cut_smooth cut_compact PositiveSource)
open Expansion (affine)
open scoped Topology Classical

namespace Centered

variable {d L R D t : ℝ} {n k : ℕ} {x y : Point 2}

theorem build (hd : d ∈ Icc 2 3) (hL : 0 < L) (hR : 1 ≤ R)
    (hk : 1 ≤ k) (hD : 1 ≤ D) (hc : D*(48*R^2)^n * (6*(48*R^2)^2) ≤ R^k)
    (hy : ‖y‖ ≤ R) : Path (base R) (direction d L R k) 200 D n y := by
  have hh := budget hd hL hR hD hc
  have hb (x) : direction d L R k x ∈ Icc 0 (base R x) := ⟨(hh x).1,(hh x).2.1⟩
  obtain ⟨⟨hs,hf⟩,hv,hg⟩ := regular d L hR k
  have he : 1 ≤ ceiling := one_le_exp (by norm_num)
  have h₁ (x) : base R x ∈ Icc (0:ℝ) 1 := cut_mem _ _
  refine ⟨positive hs.continuous hf (fun x => ⟨(h₁ x).1,(h₁ x).2.trans he⟩),
    positive hv.continuous hg (fun x => ⟨(hb x).1,((hb x).2.trans (h₁ x).2).trans he⟩),
    ⟨48*R^2,by nlinarith,?_,fun x => (hh x).2.2⟩,?_,fun t ht => (test hd hL hR hk ht hb).1⟩
  · intro x hx
    have hr := zero_lt_one.trans_le hR
    rw [direction,base,cut_zero (by positivity) (by linarith),zero_mul]
  intro t ht
  have h := (test hd hL hR hk ht hb).2
  exact ⟨h 0 (by rw [norm_zero]; linarith),h y hy⟩

end Centered

theorem paths {d D : ℝ} (hd : d ∈ Icc (2:ℝ) 3) (hD : 1 ≤ D) (n : ℕ) :
    ∃ H ≥ (200:ℝ), ∃ k : ℕ, 1 ≤ k ∧ Paths d D H n k := by
  refine ⟨200,le_rfl,2*n+5,by omega,?_⟩
  filter_upwards [Centered.enough (D := D) n] with R h
  obtain ⟨hR,hc⟩ := h
  have hr := zero_lt_one.trans_le hR
  refine ⟨Centered.base R,fun L hl y hy => ?_⟩
  let k := 2*n+5
  have hL := lt_of_lt_of_le (by positivity : 0 < R^k) hl
  refine ⟨Centered.direction d L R k,-(R^k/L^2),?_,Centered.build hd hL hR (by unfold k; omega)
    hD hc hy,fun p => ?_,fun p hp => ?_⟩
  · rw [abs_neg,abs_of_pos (by positivity : 0 < R^k/L^2)]
  · rw [Centered.complete hL hr]
    exact mul_le_of_le_one_left (exp_pos _).le (cut_mem _ _).2
  rw [Centered.complete hL hr,Centered.base,cut_one (by positivity) hp,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
