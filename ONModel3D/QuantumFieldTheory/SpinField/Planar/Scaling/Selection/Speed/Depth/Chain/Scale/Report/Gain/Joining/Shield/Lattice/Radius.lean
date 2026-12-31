module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Jump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The motion between the two observed layers grows at most as a
fixed power of the local radius. The constants are independent of
the restart size and the true lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}
open Layer (ScaleMap)
variable {T : Type} {f : T ↪ Issue L n} {mask : Issue L n → Prop}
    {r₀ : ℕ} {t u : T}
variable {m₀ : ℕ} {α δ β : ℝ}

open Filter
variable {d k : ℕ}

def rankCost (n : ℕ) := 2*(n+1:ℝ)*81^3

def powerCost (m n : ℕ) := (width m:ℝ)*(150*(3*rankCost n*5000*256))

theorem Choice.wide (c : Choice R k m₀ α δ β) : (R:ℝ) ≤ span R k m₀ := by
  have hk : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr c.ranks
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 3*k*(5000*R))
    (one_le_pow₀ (by norm_num)))
  linarith only [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α := ℝ) R),
    Nat.cast_nonneg (α := ℝ) R]

theorem Jump.polynomial (h : Jump m R (ranks n R) m₀ d) (hr : 0 < R)
    (he : (2:ℝ)^m₀ = (R:ℝ)^40) : (width m:ℝ)^d ≤ powerCost m n * (R:ℝ)^325 := by
  have ht : (256:ℝ)^(m₀+1) = 256*(R:ℝ)^320 := by
    rw [pow_succ',show (256:ℝ)^(m₀) = ((2:ℝ)^m₀)^8 by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num,he,← pow_mul]
  have hk : (ranks n R:ℝ) ≤ rankCost n * (R:ℝ)^3 := (rank_count n hr).2
  refine h.upper.trans ?_
  unfold span powerCost
  rw [ht]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity)) (by positivity))
    (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem choose (m n : ℕ) (hm : 0 < m) (hd : 0 < δ) (hu : δ ≤ 1) (β : ℝ) :
    ∃ α > (0:ℝ), ∀ᶠ a : ℕ in atTop,
      Choice (2^a) (ranks n (2^a)) (40*a) α δ β ∧
        ∃ d, Jump m (2^a) (ranks n (2^a)) (40*a) d ∧
          (width m:ℝ)^d ≤ powerCost m n * ((2^a:ℕ):ℝ)^325 := by
  obtain ⟨α,hα,h⟩ := dyadic (show 0 ≤ rankCost n by unfold rankCost; positivity) hd hu β
  refine ⟨α,hα,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨hk,he⟩ := rank_count n (show 0 < (2:ℕ)^a by positivity)
  have c := ha _ hk he
  obtain ⟨d,hj⟩ := c.jump hm
  exact ⟨c,d,hj,hj.polynomial c.large (by rw [Nat.cast_pow,Nat.cast_two,← pow_mul,Nat.mul_comm])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
