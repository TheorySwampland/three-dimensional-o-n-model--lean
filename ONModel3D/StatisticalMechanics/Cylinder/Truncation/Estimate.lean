module

public import ONModel3D.StatisticalMechanics.Cylinder.Truncation.Passage
public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Observe.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Compact.Result

/-! Quantify the error at finite frequency cutoff using square and mixed observations of the two-layer law. -/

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

theorem estimate (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hρ : 0 < ρ) (hμ : 0 < μ)
    (hi : Angular.Input N β ρ μ) (hA : Shape.Asymptotic N β ρ)
    (hr : 0 < r) (hR : r ≤ R) (hM : r + R = 2 * M)
    (h : Observe.Weak N β ρ A r R) (h' : Observe.Weak N β ρ A R R)
    (hL : Tendsto L atTop Shape.widths) (hu : Tendsto u atTop (𝓝 g.val))
    (hx : Tendsto (fun n => Real.sqrt (L n).val • ((column (u n)).val - (north N).val))
      atTop (𝓝 (Chart.pack (x,0))))
    (hτ : ∀ k, Tendsto (fun n => Fock.translation (y n) k) atTop (𝓝 (τ k)))
    {C : ℝ} (hC : Density (reference N S) (amplitude ρ r) (amplitude ρ R)
      ((R : ℝ)^Shape.d N * C)) (he : 0 < ε) :
    ∀ᶠ n in atTop, |Affinity.I β r (u n) (y n) - paired S ρ r g x τ| ≤
      ε + cost N C r R S := by
  have := Reading.borel_space N S
  have hR' := hr.trans_le hR
  have hn := (Compact.phase hτ).2.2
  have hs : Tendsto (fun n => Real.sqrt (L n).val * dist (column (u n)) (north N))
      atTop (𝓝 (Real.sqrt (∑ i, x i ^ 2))) := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Compact.pack_norm, ← dist_eq_norm, Subtype.dist_eq] using hx.norm
  have hd := deficit hN hβ hρ hμ hi hA hR' hL hs g hn y S
  have ha := AngularLimit.allowance_nonneg N R
  have hm : 1 ≤ exp R := Real.one_le_exp (Nat.cast_nonneg _)
  have hd' : 0 ≤ 2 * allowance N R + exp (-π * R) := by positivity
  exact Hellinger.transfer hC (shifted_density hC g x hn)
    (Observe.read hβ hr hR' h h' hL S)
    (Observe.turned hN hβ hρ hr hR' h h' hL hu hx hτ S)
    (Eventually.of_forall fun n => Reading.measurable_X N (L n) S A)
    (tail_bound N S hr hR' hM).2 hm hd' hd he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Truncation
end
