module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Geometry

/-! Normalize the signed reading by the thermal level and the step length. A spin probe gives the lower bound, and the separated-window estimates bound scores on macroscopic scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Maximum (strength strength_le strength_attained)
open Sequence (Window)

namespace Derivative

variable {i A : ℕ} {d : Fin 3} {j : ℕ} {v : ℤ} {H : ℝ}

def legAt (s : Sequence ν) (i : ℕ) (x y : Site) (d : Fin 3) (v : ℤ) :=
  s.signedLeg i (x+shift d v) y d (s.ratio i x y)

def price (s : Sequence ν) (i : ℕ) (x y : Site) (d : Fin 3) (j : ℕ) (v : ℤ) :=
  strength (s.β i) (legAt s i x y d v) (4*j)

def score (s : Sequence ν) (i : ℕ) (x y : Site) (d : Fin 3) (j : ℕ) (v : ℤ) :=
  price s i x y d j v * level (s.β i) (4*j) / (s.L i)^2 / ((j:ℝ)/s.n i)

def ProbeBound (H : ℝ) := ∀ β ∈ Set.Ioc 0 betaChi, ∀ r : ℕ, 2 ≤ r → ∀ u ∈ box r,
  high β 128 (probe u) (4*r) ≤ H * level β (4*r)

structure Setup (s : Sequence ν) (i K A : ℕ) (x y : Site) (C H δ : ℝ) : Prop where
  window : Window s i (K+1) A C
  region : Region x y K (s.n i) A
  large : δ*s.n i ≤ A
  positive : 0 < δ
  bound : ProbeBound H
  probe_pos : 0 < H

namespace Setup

variable (h : Setup s i K A x y C H δ)
include h

theorem ratio_bound :
    |s.ratio i x y| ≤ 2*C^2*H*Real.sqrt ((1/δ)^3) := by
  have w := h.window
  have ha := w.first
  have hu := w.last
  have hc := w.pos
  have hh := h.probe_pos
  have hd := h.positive
  have hp := Sequence.L_pos w.row
  have hx := h.region.start
  have hy := h.region.second
  have hq := w.pair_pos hx hy
  have hgap : 32*(A:ℝ) ≤ ‖y-x‖ := by linarith only [h.region.apart,Nat.cast_nonneg (α := ℝ) A]
  have ho := (w.legs _ hx _ hy hgap (4*A) (by omega) le_rfl Flip.zero).2
  have hz : (0:Site) ∈ box A := mem_box_norm.mpr (by simp)
  have hl := Sequence.level_at w.row hd (show 0 < 4*A by omega) hu
    (h.large.trans (by exact_mod_cast show A ≤ 4*A by omega))
  have ht := (ho.strong _ (probe_continuous 0) (probe_depends (Cut.box_subset (by omega) hz))).trans
    (mul_le_mul_of_nonneg_left ((h.bound _ (Length.in_band w.row.band) A ha 0 hz).trans
      (mul_le_mul_of_nonneg_left hl hh.le)) (mul_pos hc hp).le)
  rw [w.outer_probe,Flip.act_zero,add_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at ht
  rw [Sequence.ratio,abs_div,abs_of_pos hq,div_le_iff₀ hq]
  refine ht.trans ?_
  have hb := mul_le_mul_of_nonneg_left (w.lower _ hx _ hy)
    (show 0 ≤ 2*C*H*Real.sqrt ((1/δ)^3) by positivity)
  linarith only [hb]

theorem leg_bound (d : Fin 3) (hv : |v| ≤ (A:ℤ)) (hr : 1 ≤ r) (hr' : r ≤ 4*A) :
    LegBound (s.β i) r (legAt s i x y d v)
      (8*(C*s.L i + |s.ratio i x y| * (C*s.L i))) := by
  obtain ⟨hz,hg⟩ := h.region.centre d hv
  have hh := h.window.legs _ hz _ h.region.second
    (by linarith only [hg,Nat.cast_nonneg (α := ℝ) A]) r hr hr'
  exact LegBound.project d fun g => (hh g).2.subtract ((hh g).1.scale _)

theorem sharp (d : Fin 3) (hj : 2 ≤ j) (hj' : j ≤ A) (hv : |v| ≤ (j:ℤ)) :
    0 ≤ price s i x y d j v ∧
      Strong (s.β i) 128 (legAt s i x y d v) (4*j) (price s i x y d j v) := by
  have hp := Sequence.L_pos h.window.row
  have hc := h.window.pos
  have hu := h.leg_bound d (v := v) (by omega) (show 1 ≤ 4*j by omega) (by omega)
  exact strength_attained (by positivity) hu.strong

theorem score_mul (d : Fin 3) (hj : 2 ≤ j) (v : ℤ) :
    score s i x y d j v * ((j:ℝ)/s.n i) * s.L i^2 =
      price s i x y d j v * level (s.β i) (4*j) := by
  have hp := Sequence.L_pos h.window.row
  have hn := s.pos i
  rw [score,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem bounded (d : Fin 3) {t : ℝ} (ht : 0 < t) (hj : 2 ≤ j) (hj' : j ≤ A)
    (htj : t*s.n i ≤ j) (hv : |v| ≤ (j:ℤ)) :
    score s i x y d j v ≤
      8*(C+2*C^2*H*Real.sqrt ((1/δ)^3)*C)*Real.sqrt ((1/t)^3)/t := by
  have hp := Sequence.L_pos h.window.row
  have hc := h.window.pos
  have hh := h.probe_pos
  have hd := h.positive
  have hn := s.pos i
  have hu := h.leg_bound d (v := v) (by omega) (show 1 ≤ 4*j by omega) (by omega)
  let V := 8*(C+2*C^2*H*Real.sqrt ((1/δ)^3)*C)
  have hV : 0 < V := by unfold V; positivity
  have h₁ : price s i x y d j v ≤ V*s.L i := by
    refine (strength_le (by positivity) hu.strong).trans ?_
    unfold V
    rw [mul_assoc _ (_+_),add_mul,mul_assoc _ C]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.ratio_bound (mul_pos hc hp).le)) (by norm_num)
  have h₂ := Sequence.level_at h.window.row ht (show 0 < 4*j by omega)
    (by have := h.window.last; omega) (htj.trans (by exact_mod_cast show j ≤ 4*j by omega))
  have h₃ := level_pos (Length.in_band h.window.row.band) (show 1 ≤ 4*j by omega)
  have h₄ : t ≤ (j:ℝ)/s.n i := (le_div_iff₀ (by positivity)).mpr htj
  rw [score]
  refine div_le_div₀ (by positivity) ?_ ht h₄
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  exact (mul_le_mul h₁ h₂ h₃.le (mul_pos hV hp).le).trans_eq (by unfold V; ring)

end Setup
end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
