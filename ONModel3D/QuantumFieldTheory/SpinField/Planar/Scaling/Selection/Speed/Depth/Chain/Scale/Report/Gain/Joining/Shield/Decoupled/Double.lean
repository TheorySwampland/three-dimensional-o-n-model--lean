module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Sum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Sum the two indices of the reversed diagram and its forward test absolutely before collecting equal total degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

def diagonals (T : Reading W) (θ : Wide) (x : ℕ → N W) (t : ℝ) (p : ℕ × ℕ) :=
  t ^ p.2 * (t ^ p.1 * N.eval W (x p.1) (T θ p.2))

variable {x : ℕ → N W} {C M : ℝ}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used (l+j))
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2)

include h hq hg hn hc hx hC hM hp hd

theorem Decoupled.absolute :
    Summable (diagonals T θ x t) := by
  let p := 2*(q.mean g)^(exponent F η c)
  let E := exp (2*charge B δ η θ*|t| *n)
  let b := p*(δ⁻¹)^l*M*E
  have hq' := q.mean_nonneg fun i => (hg i).1
  have hδ := hq.positive
  have hp' : 0 ≤ p := by unfold p; positivity
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hb : 0 ≤ b := by unfold b; positivity
  have hs := (hasSum_geometric_two.mul_left b).summable
  have hv := summable_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  have ha := charge_nonneg D hδ
  apply Summable.of_norm_bounded
    (hs.mul_of_nonneg hv (fun _ => by positivity) (fun _ => by positivity))
  rintro ⟨i,j⟩
  simp only [diagonals,Real.norm_eq_abs,abs_mul,abs_pow]
  have hu : |N.eval W (x i) (T θ j)| ≤
      p * (δ⁻¹)^(l+i) * (M*C^i) * coefficient (charge B δ η θ) n j :=
    (h.estimate hq hg _ (hx i) hn _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp _) (by positivity))
        (by unfold coefficient; positivity))
  have hj := coefficient_bound ha (abs_nonneg t) hc n j
  calc
    _ ≤ |t|^j * (|t|^i * (p * (δ⁻¹)^(l+i) * (M*C^i) * coefficient (charge B δ η θ) n j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity)
    _ = p * (δ⁻¹)^l * M * (δ⁻¹*C*|t|)^i * (coefficient (charge B δ η θ) n j * |t|^j) := by
      simp only [mul_pow,pow_add]
      ring
    _ ≤ p * (δ⁻¹)^l * M * (1/2)^i * (E * (3/4)^j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd _)
        (by positivity)) hj (by unfold coefficient; positivity) (by positivity)
    _ = b * (1/2)^i * (3/4)^j := by unfold b; ring

theorem Decoupled.diagonal :
    HasSum (fun n => ∑ i ∈ range (n+1), t^(n-i)*(t^i*N.eval W (x i) (T θ (n-i))))
      (∑' i, t^i * series T θ (x i) t) := by
  have hs := h.absolute hq hg hn hc hx hC hM hp hd
  have ht := hs.hasSum.prod_fiberwise (g := fun i => t^i * series T θ (x i) t)
    (fun i => ((h.sum hq hg hn hc le_rfl _ (hx i)).1.mul_left (t^i)).congr_fun
      (fun j => by simp only [diagonals]; ring))
  have hf := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr
    (ht.tsum_eq.symm ▸ hs.hasSum : HasSum (diagonals T θ x t) (∑' i, t^i * series T θ (x i) t))
  refine hf.sigma (fun n => ?_)
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => t^j * (t^i*N.eval W (x i) (T θ j))),← sum_finset_coe]
  exact hasSum_fintype _

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
