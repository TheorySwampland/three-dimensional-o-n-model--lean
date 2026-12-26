module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Cutoff
public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Result

/-! Use the large-aspect angular approximation, with an exponentially growing cutoff on the density ratios. -/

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

/-- The physical long-time approximation controls the deficit for every finite mode set. -/
theorem deficit (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ)
    (hR : 0 < R) (hL : Tendsto L atTop Shape.widths)
    (hx : Tendsto (fun n => Real.sqrt (L n).val * dist (column (u n)) (north N))
      atTop (𝓝 (Real.sqrt (∑ i, x i ^ 2))))
    (g : H N) (hn : ∀ k, ‖τ k‖ = 1) (y : ∀ n, Square (L n)) (S : Finset Label) :
    ∀ᶠ n in atTop, paired S ρ R g x τ - Affinity.I β R (u n) (y n) ≤
      2 * allowance N R + exp (-π * R) := by
  have he := half_pos (exp_pos (-π * R))
  have hl := AngularLimit.overlap_limit hρ hR (hL.mono_right Shape.widths_le) hx
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hl
  filter_upwards [hL.eventually (AngularLimit.compare hN hβ hρ hμ hi hA hR he),
    (Metric.tendsto_nhds.mp hl) _ he] with n ha hb
  rw [Real.dist_eq] at hb
  linarith only [(abs_lt.mp hb).1, (abs_le.mp (ha (u n) (y n))).1, paired_le S hρ hR g x hn]

theorem large_time (N : ℕ+) (r : ℕ) (C : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, r ≤ R ∧ (∃ M : ℕ, r+R = 2*M) ∧
      √((R:ℝ)^Shape.d N * C) / exp R + exp R ^ 2 *
        (2 * allowance N R + exp (-π * R)) < ε := by
  obtain ⟨D,hD,h⟩ := AngularLimit.decay N
  have hd := (fourth_decay (Shape.d N) C).add (mass_decay (D+1))
  rw [add_zero] at hd
  obtain ⟨j,hj⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hε))
  let R := r + 2*j + 2
  refine ⟨R,by omega,⟨r+j+1,by omega⟩, ?_⟩
  refine lt_of_le_of_lt (add_le_add_right ?_ _) (hj R (by omega))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [add_mul, one_mul]
  exact add_le_add_left (h R (by omega)) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
