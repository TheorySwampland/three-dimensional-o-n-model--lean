module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Improvement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Absorb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Simultaneous moment bounds on all dyadic subblocks. The first
field-to-field moment retains the squared field divided by the
density of the observed subblock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative (block block_card duration duration_pos exists_stride)
open NonGaussian.Relative.Weak (State)
open NonGaussian.NearLeg (exists_order)
open NonGaussian.Threshold (boxDensity boxDensity_pos free_at_chi)
open Scaling.Thermal.Length.Weak (level)
open Twist.Row.Retain.Weak (Interior)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {s : ℕ} {A : Finset Site} {P : Site → V} {o : Site}
    {δ f M ρ : ℝ}

theorem field_first (hi : Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ)
    (ho : block o s ⊆ A) (hf : 0 ≤ f)
    (he : f^2 / boxDensity (XY.freeState betaChi) (2^s) ≤ 1/4096)
    (hx : ∀ y ∈ A, R.moment (P y) 1 ≤ f)
    (hq : ∀ y ∈ A, moment (Mark.fromSite R (P y)) P (block o s) 1 ≤ f*M) :
    moment (Trail.expectation R) P (block o s) 1 ≤
      16384 * (f^2 / boxDensity (XY.freeState betaChi) (2^s)) * M := by
  have hu := boxDensity_pos free_at_chi (by positivity : 0 < (2:ℕ)^s)
  have hs : 4*1024*f^2 ≤ boxDensity (XY.freeState betaChi) (2^s) := by
    rw [div_le_iff₀ hu] at he
    linarith only [he]
  have hd : (block o s).Nonempty := by
    have hp : 0 < ((block o s).card:ℝ) := by rw [block_card]; positivity
    exact Finset.card_pos.mp (Nat.cast_pos.mp hp)
  rw [moment_one,← Finset.sum_coe_sort (block o s),show (16384:ℝ) = 16*1024 by norm_num]
  refine Mark.field_first R (by norm_num) hu hf hs hd (fun z => hx z (ho z.property)) ?_ ?_
  · intro z
    rw [Finset.sum_coe_sort]
    exact Vacuum.row_inside free_at_chi hi ho z.property
  intro y
  have hy := hq y (ho y.property)
  rw [moment_one,← Finset.sum_coe_sort (block o s)] at hy
  exact hy

/-- Fixing an arbitrary order gives a common bound at every order
up to it. The field-to-field functional keeps its original mass. -/
theorem moments (hρ : 0 ≤ ρ) (hr : ρ < 3) (p : ℕ) :
    ∃ ε B θ : ℝ, 0 < ε ∧ 0 < B ∧ 0 < θ ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
        (R : Rotor V E) (P : Site → V) (A : Finset Site) (f : ℝ),
        0 < f → f ≤ ε * level betaChi (2^N) →
        Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ →
        (∀ y ∈ A, R.moment (P y) 1 ≤ f) →
        ∀ s ≤ N, ∀ o : Site, block o s ⊆ A →
          let T := B * duration (XY.freeState betaChi) ρ s
          (∀ y ∈ A, ∀ k ≤ p, moment (Mark.fromSite R (P y)) P (block o s) k ≤ f * T^k) ∧
          (∀ k, 0 < k → k ≤ p → moment (Trail.expectation R) P (block o s) k ≤ θ * T^k) ∧
          moment (Trail.expectation R) P (block o s) 1 ≤
            16384 * (f^2 / boxDensity (XY.freeState betaChi) (2^s)) * T := by
  obtain ⟨m,hm,h₁,hp,hg⟩ := exists_order hr p
  obtain ⟨n,hn,hs⟩ := exists_stride (ρ := ρ) (m := m) (sub_pos.mpr hg)
  obtain ⟨θ,ε,B,hθ,hε,hB,h⟩ :=
    (improves hρ hr m hm h₁ n).control hr (by omega) hn hs
  obtain ⟨η,hη,he⟩ := field_cap (by norm_num : (0:ℝ) < 1/4096)
  refine ⟨min ε η,B,θ,lt_min hε hη,hB,hθ,fun N => ?_⟩
  obtain ⟨δ,hδ,hc⟩ := h N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ R P A f hf hf' hi hx s hs' o ho T
  have hl : 0 ≤ level betaChi (2^N) := Real.sqrt_nonneg _
  have hc' := hc R P A f hf
    (hf'.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hl)) hi hx
  have ht := he hs' hf (hf'.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hl))
  obtain ⟨hq,hw⟩ := hc' s hs' o ho
  refine ⟨fun y hy k hk => hq y hy k (hk.trans hp),
    fun k hk hk' => hw k hk (hk'.trans hp),field_first hi ho hf.le ht hx ?_⟩
  intro y hy
  simpa only [pow_one] using hq y hy 1 (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
