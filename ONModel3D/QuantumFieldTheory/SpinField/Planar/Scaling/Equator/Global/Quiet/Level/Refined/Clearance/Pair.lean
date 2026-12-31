module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Clearance.Chord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two nearly incident supports can only cost two short radial
intervals, including when the circles are tangent or disjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance

open Set Metric Transverse
open scoped ComplexConjugate Topology Classical

variable {p q c x y z u v : ℂ} {r s t d ρ ε a K R : ℝ}

variable {i j : ℂ × ℝ} {L : Finset (ℂ × ℝ)} {n : ℕ}

structure Fine (s a R : ℝ) : Prop where
  pos : 0 < s
  small : s ≤ 1/10000
  width : 0 < a
  narrow : a ≤ 1/512
  radius : 1 ≤ R
  lower : 8*s^12 ≤ s^4
  thin : 4*s^12 ≤ a*s
  ratio : 128*R^2*s^6 ≤ a^2

structure Family (L : Finset (ℂ × ℝ)) (s R : ℝ) (n : ℕ) : Prop where
  count : L.card ≤ n
  lower : ∀ i ∈ L, s^4 ≤ i.2
  upper : ∀ i ∈ L, i.2 ≤ R
  gap : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → s^4 ≤ dist i j

def Near (i j : ℂ × ℝ) (s : ℝ) (x : ℂ) : Prop :=
  dist x i.1 = i.2 ∧ |dist x j.1 - j.2| ≤ s^12

theorem Near.far (h : Near i j s x) (f : Fine s a R) (hg : s^4 ≤ dist i j) :
    s^4 ≤ 2*dist i.1 j.1 := by
  rw [Prod.dist_eq,Real.dist_eq] at hg
  rcases le_max_iff.mp hg with hg|hg
  · linarith only [hg,show 0 ≤ dist i.1 j.1 from dist_nonneg]
  have ht := abs_sub_le i.2 (dist x j.1) j.2
  have hu : |i.2 - dist x j.1| ≤ dist i.1 j.1 := by
    rw [← h.1,dist_comm x i.1,dist_comm x j.1]
    exact abs_dist_sub_le ..
  linarith only [hg,ht,hu,h.2,f.lower,pow_nonneg f.pos.le 12]

theorem Near.diameter (h : Near i j s x) (k : Near i j s z) (f : Fine s a R)
    (hg : s^4 ≤ dist i j) (hi : i.2 ≤ R) (hj : j.2 ≤ R)
    (he : side i.1 j.1 x = side i.1 j.1 z) :
    dist x z ≤ a*s := by
  have hs := f.pos
  have hr := zero_lt_one.trans_le f.radius
  have hd := h.far f hg
  have hp : i.1 ≠ j.1 := dist_pos.mp (by linarith only [hd,pow_pos hs 4])
  have hc := (chords h.1 k.1 hp he).1
  have hu : s^12 ≤ 1 := pow_le_one₀ hs.le (by linarith only [f.small])
  have hw : |dist x j.1 ^ 2 - dist z j.1 ^ 2| ≤ 2*s^12*(4*R) := by
    rw [sq_sub_sq,abs_mul,mul_comm |dist x j.1 + dist z j.1|]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · linarith only [abs_sub_le (dist x j.1) j.2 (dist z j.1),h.2,
        (abs_sub_comm j.2 (dist z j.1)).trans_le k.2]
    rw [abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    linarith only [(abs_le.mp h.2).2,(abs_le.mp k.2).2,hj,hu,f.radius]
  have hv := hc.trans (mul_le_mul (by linarith only [hi] : 2*i.2 ≤ 2*R)
    hw (abs_nonneg _) (by positivity))
  have hl := mul_le_mul_of_nonneg_left hd (sq_nonneg (dist x z))
  have ha := f.width
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ a*s)).mp
  apply (mul_le_mul_iff_left₀ (pow_pos hs 4)).mp
  linarith only [hl,hv,mul_le_mul_of_nonneg_right f.ratio (pow_pos hs 6).le,
    show 0 ≤ R^2*s^12 by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clearance
