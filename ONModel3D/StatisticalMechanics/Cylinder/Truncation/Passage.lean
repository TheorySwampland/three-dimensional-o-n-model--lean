module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Deficit

/-! Choose a longer aspect ratio of the same parity, then a finite frequency set and finally the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation

open MeasureTheory Filter Hellinger
open Mehler (Label)
open Restriction (H)
open scoped Topology ComplexConjugate BoundedContinuousFunction

variable {N : ℕ+} {S : Finset Label} {r R M : ℕ} {ρ β : ℝ}
  {g : H N} {x : Rotor.Field N} {τ : Momentum → ℂ}

open Direction (column north)
open AngularLimit (allowance)
open Real

variable {μ ε A : ℝ} {L : ℕ → ℕ+} {u : ℕ → GroupO N} {y : ∀ n, Square (L n)}

open Real

def cost (N : ℕ+) (C : ℝ) (r R : ℕ) (S : Finset Label) :=
  8 * (√(1 - tail N S r R) + √((R:ℝ)^Shape.d N * C) / exp R +
    exp R ^ 2 * (2 * allowance N R + exp (-π * R)))

theorem small_cost (N : ℕ+) (hr : 0 < r) (C : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, r ≤ R ∧ (∃ M : ℕ, r+R = 2*M) ∧
      ∀ᶠ S : Finset Label in atTop, cost N C r R S < ε := by
  obtain ⟨R,hR,⟨M,hM⟩,he⟩ := large_time N r C (show 0 < ε/16 by positivity)
  refine ⟨R, hR, ⟨M,hM⟩,?_⟩
  have ht := ((tail_one N hr (hr.trans_le hR) hM).const_sub (1:ℝ)).sqrt
  rw [sub_self, Real.sqrt_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))] with S hS
  unfold cost
  linarith only [he, hS]

theorem passage (hρ : 0 < ρ) (hr : 0 < r) (g : H N) (x : Rotor.Field N) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ k, ‖τ k‖ = 1)
    {f : ℕ → ℝ} {C : ℝ}
    (h : ∀ R : ℕ, r ≤ R → (∃ M : ℕ, r + R = 2*M) →
      ∀ S : Finset Label, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        |f n - paired S ρ r g x τ| ≤ δ + cost N C r R S) :
    Tendsto (fun n => (f n : ℂ)) atTop (𝓝 (Local.factor ρ r x * Fock.partition r τ g)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : (0:ℝ) < ε / 3 := by positivity
  obtain ⟨R,hR,hM,hS⟩ := small_cost N hr C ht
  obtain ⟨S,hs,he⟩ := (hS.and
    ((Metric.tendsto_nhds.mp (paired_limit hρ hr g x h₀ ha hn)) _ ht)).exists
  filter_upwards [h R hR hM S _ ht] with n h₁
  refine (dist_triangle _ (paired S ρ r g x τ : ℂ) _).trans_lt ?_
  rw [dist_eq_norm_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  linarith only [h₁, hs, he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
