module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Separated tests with a strictly positive Newton pairing -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

/-- The separated pressure comparison in the scalar limit. -/
def SeparatedTilts (P : FieldLaw 1) : Prop :=
  ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
    (∃ d : ℝ, 0 < d ∧ ∀ x y, f x ≠ 0 → g y ≠ 0 → d ≤ ‖x - y‖) →
    TiltBound P.toMeasure (fun ω => ω (componentTest 0 f)) (fun ω => ω (componentTest 0 g))

namespace Newton

theorem pair_pos {f g : RealTest} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    {x y : Point 2} (hx : 0 < f x) (hy : 0 < g y) (hlt : x 0 < y 0) :
    0 < newtonPair f g := by
  let U := {p : Point 2 × Point 2 | 0 < f p.1 ∧ 0 < g p.2 ∧ p.1 0 < p.2 0}
  have hu : IsOpen U :=
    (isOpen_lt continuous_const (f.continuous.comp continuous_fst)).inter
      ((isOpen_lt continuous_const (g.continuous.comp continuous_snd)).inter
        (isOpen_lt ((continuous_apply 0).comp continuous_fst)
          ((continuous_apply 0).comp continuous_snd)))
  have hn : U.Nonempty := ⟨(x,y), hx, hy, hlt⟩
  unfold newtonPair
  refine (integral_pos_iff_support_of_nonneg
    (fun p => div_nonneg (mul_nonneg (hf _) (hg _)) (by positivity))
    (integrable_newton_pair f g)).mpr ((hu.measure_pos volume hn).trans_le (measure_mono ?_))
  intro p hp
  have hs : 0 < ∑ i, (p.1 i - p.2 i)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨0, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hp.2.2.ne)⟩
  exact (div_pos (mul_pos hp.1 hp.2.1) (by positivity)).ne'

theorem exists_tests {P : FieldLaw 1} (ht : SeparatedTilts P) :
    ∃ f g : RealTest, HasCompactSupport ⇑f ∧ HasCompactSupport ⇑g ∧
      0 < newtonPair f g ∧
      TiltBound P.toMeasure (fun ω => ω (componentTest 0 f)) (fun ω => ω (componentTest 0 g)) := by
  let a : Point 2 := fun _ => 5
  let b (x : Point 2) : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let f (x : Point 2) : RealTest := (b x).hasCompactSupport.toSchwartzMap (b x).contDiff
  have hn (x y) : 0 ≤ f x y := (b x).nonneg' y
  have hp (x) : 0 < f x x := one_pos.trans_eq ((b x).one_of_mem_closedBall
    (Metric.mem_closedBall_self (b x).rIn_pos.le)).symm
  have hd {x y : Point 2} (hx : f x y ≠ 0) : dist y x < 2 := by
    have hy : y ∈ Function.support (b x) := hx
    rw [(b x).support_eq, Metric.mem_ball] at hy
    exact hy
  refine ⟨f 0, f a, (b 0).hasCompactSupport, (b a).hasCompactSupport,
    pair_pos (hn _) (hn _) (hp _) (hp _) (by norm_num [a]),
    ht _ _ (b 0).hasCompactSupport (b a).hasCompactSupport (hn _) (hn _)
      ⟨1, one_pos, ?_⟩⟩
  intro x y hx hy
  have h₀ : dist 0 a = 5 := by simp [a, dist_zero_left, pi_norm_const]
  rw [← dist_eq_norm]
  linarith only [h₀, hd hx, hd hy, dist_comm 0 x, dist_triangle 0 x a, dist_triangle x y a]

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
