module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the order and stride before the separation threshold, then
choose the reduction factor after the iteration constant is fixed.
The resulting bound holds for all finite graphs at the chosen tolerance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open NonGaussian.Relative (gain penalty exists_stride exists_ratio)
open NonGaussian.Threshold (free_at_chi)
open NonGaussian.NearLeg (exists_order)
open Time.Average (moment_one)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative.Weak (State)
open Scaling.Thermal.Length.Weak (level)
open Twist.Row

variable {ρ : ℝ} {m n : ℕ}

theorem Improves.control (h : Improves ρ m n) (hρ : ρ < 3) (hm : 0 < m)
    (hn : 1 ≤ n) (hs : 2 * penalty m ≤ ((2:ℝ)^n)^(gain ρ m)) :
    ∃ θ ε B : ℝ, 0 < θ ∧ 0 < ε ∧ 0 < B ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
        (R : Rotor V E) (P : Site → V) (A : Finset Site) (f : ℝ),
        0 < f → f ≤ ε * level betaChi (2^N) →
        Retain.Weak.Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ →
        (∀ y ∈ A, R.moment (P y) 1 ≤ f) → Control R P A N m ρ f θ B := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨C,hr⟩ := exists_ratio free_at_chi hs j 1
  have hC := zero_lt_one.trans_le hr.pos
  let a := 1/(C*4^m)
  have ha : 0 < a := by unfold a; positivity
  have hc : C*a*4^m = 1 := by unfold a; field_simp
  obtain ⟨θ,ε,U₀,hθ,hε,hU₀,ht⟩ := hj a ha
  let B := max U₀ (max (1/a) (2/(a*θ)))
  have hB : 0 < B := zero_lt_one.trans_le (hU₀.trans (le_max_left ..))
  refine ⟨θ,ε,B,hθ,hε,hB,fun N => ?_⟩
  obtain ⟨δ,hδ,hδ'⟩ := ht N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P A f hf hf' hI hcap
  refine control_of_halving hρ hf hθ hB hcap ?_
  intro U hU hu
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hU
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₁
  exact (hδ' R P A f hf hf' hI hcap U h₀ hu).halve hr hm hn ha hc hf hθ
    (hU₀.trans h₀) ((div_le_iff₀' ha).mp h₂) ((div_le_iff₀' (mul_pos ha hθ)).mp h₃) hcap

theorem Improves.block (h : Improves ρ m n) (hρ : ρ < 3) (hm : 0 < m)
    (hn : 1 ≤ n) (hs : 2 * penalty m ≤ ((2:ℝ)^n)^(gain ρ m)) :
    BlockAverage ρ := by
  obtain ⟨θ,ε,B,_,hε,hB,ht⟩ := h.control hρ hm hn hs
  refine ⟨ε,B,hε,hB,fun N => ?_⟩
  obtain ⟨δ,hδ,hδ'⟩ := ht N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P A f hf hf' hI hcap y hy o ho
  have hctrl := hδ' R P A f hf hf' hI hcap
  have he := (hctrl N le_rfl o ho).1 y hy 1 hm
  rw [moment_one,pow_one] at he
  exact he.trans_eq (by ring)

/-- It suffices to improve the first field moment and the separated
top moments for high odd orders. -/
theorem block_of_improves (hρ : ρ < 3)
    (h : ∀ m : ℕ, Odd m → 3 ≤ m → ∀ n : ℕ, Improves ρ m n) :
    BlockAverage ρ := by
  obtain ⟨m,hm,hm',_,hg⟩ := exists_order hρ 3
  obtain ⟨n,hn,hs⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  exact (h m hm hm' n).block hρ (by omega) hn hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
