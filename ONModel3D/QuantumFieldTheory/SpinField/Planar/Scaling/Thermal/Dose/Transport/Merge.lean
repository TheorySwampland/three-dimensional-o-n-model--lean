module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Profile

/-! Keep the parent root factor when many residual trees are joined.
A nonempty family with no magnetic legs leaves one thermal factor.
For a single magnetic leg it leaves one magnetic factor. Two separated
magnetic factors together cost one diameter mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Stress.Fixed (prediction)
open Cumulant Forest Prediction Finset MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K n : ℕ} {x : I → LatticeBond} {z : I}
  {q : I → Prop} [DecidablePred q] {flag : Bool} {j : Fin 2}
  {g : I → I} {p : Choice I} {a W D G : ℝ}

private theorem powers (hw : 1 ≤ W) (g : I → I) (s : Finset I) (Z : ℝ)
    (hz : 0 ≤ Z) :
    (W * Z)^(leftover g s).card ≤ ∏ A ∈ leftover g s, W^A.card * Z := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg (zero_le_one.trans hw) hz)
    fun A hA => mul_le_mul_of_nonneg_right ?_ hz
  exact le_self_pow₀ hw (card_pos.mpr (ne_empty_iff_nonempty.mp
    (mem_leftover.mp hA).1)).ne'

theorem roots_bound (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (hR : 0 < R)
    (hn : 0 < n) (hd : 0 < D) (hdn : D ≤ n) (hw : Control ν a W)
    (hv : Valid g q K p) (hl : (leftover g p.1).Nonempty) (flag : Bool) :
    mark R a D * (∏ A ∈ leftover g p.1, price ν R n (legs q flag A)) ≤
      (∏ A ∈ leftover g p.1, W^A.card * mark R a D) * price ν R n (legs q flag univ) := by
  have h₁ := mul_le_mul_of_nonneg_left (mark_mono hR ha hd hdn)
    (zero_le_one.trans hw.one)
  obtain ⟨hu,hs⟩ := hw.cover hν ha hR hn
  have hz := (zero_le_one.trans (mark_one_le ha R D))
  have he := product_signal (hot_pos hν R n) (spin_pos hν hR hn)
    (hu.trans h₁) (hs.trans h₁)
    (one_le_mul_of_one_le_of_one_le hw.one (mark_one_le ha R D)) (legs q flag) hl
  rw [legs_sum hv] at he
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    (powers hw.one _ _ _ hz) (price_pos hν hR hn _).le))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hz hw.one)
    (prod_nonneg fun _ _ => (price_pos hν hR hn _).le)

theorem merge (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (hR : 0 < R)
    (hn : 0 < n) (hd : 0 < D) (hdn : D ≤ n) (hw : Control ν a W)
    (hv : Valid g q K p) (hl : (leftover g p.1).Nonempty) (hg : 0 ≤ G)
    (t : Finset I → Cumulant.Tree I)
    (h : prediction (piece ν T M R K x q flag j z g p.1) n ≤
        ∏ A ∈ leftover g p.1, G^A.card * (t A).product R a x A *
          price ν R n (legs q flag A)) :
    mark R a D * prediction (piece ν T M R K x q flag j z g p.1) n ≤
      (∏ A ∈ leftover g p.1, (G*W)^A.card * branch R a x (fun _ => D) (t A) A) *
        price ν R n (legs q flag univ) := by
  have he := roots_bound hν ha hR hn hd hdn hw hv hl flag
  have hp : 0 ≤ ∏ A ∈ leftover g p.1, G^A.card * (t A).product R a x A :=
    prod_nonneg fun _ _ => mul_nonneg (pow_nonneg hg _) (Real.exp_pos _).le
  rw [prod_mul_distrib] at h
  refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he hp).trans_eq ?_
  simp only [mul_pow,branch,prod_mul_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
