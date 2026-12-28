module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Step

/-! # A row bound stable under repeated magnetic insertions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Δ : ℝ} {a : Word} {b : Fin a.length → ℝ} {z : Point 2}

/-- Only the original points require a discount. Each newly inserted
point is charged with weight one. The reserve proportional to the
one-point mass pays for the next row entry. -/
structure Control (Δ : ℝ) (a : Word) (b : Fin a.length → ℝ) : Prop where
  pos : ∀ i, 0 < b i
  le : ∀ i, b i ≤ 1
  total : (∑ j, b j * mass Δ (a.point j)) ≤ 2
  row : ∀ i, (∑ j, b j * edge Δ (a.point i) (a.point j)) +
    2 * cost Δ * mass Δ (a.point i) ≤ 1 + 4 * cost Δ

theorem control (hd : 0 < Δ) (a : Word) : ∃ b, Control Δ a b := by
  let M := ∑ j, mass Δ (a.point j)
  let R (i : Fin a.length) := ∑ j, edge Δ (a.point i) (a.point j)
  let B := 1 + M + ∑ i, R i
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => mass_nonneg _ _
  have hR (i : Fin a.length) : 0 ≤ R i := Finset.sum_nonneg fun _ _ => edge_nonneg _ _ _
  have hR' : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => hR i
  have hB : 1 ≤ B := by unfold B; linarith
  have hB' : 0 < B := one_pos.trans_le hB
  refine ⟨fun _ => B⁻¹, fun _ => inv_pos.mpr hB',
    fun _ => inv_le_one_of_one_le₀ hB, ?_, fun i => ?_⟩
  · rw [← Finset.mul_sum]
    exact (inv_mul_le_one_of_le₀ (show M ≤ B by unfold B; linarith) hB'.le).trans
      one_le_two
  · rw [← Finset.mul_sum]
    have hi : R i ≤ B :=
      (Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (by positivity))
    have h₁ := inv_mul_le_one_of_le₀ hi hB'.le
    have h₂ := mul_le_mul_of_nonneg_left (mass_le hd (a.inside i).le) (cost_pos Δ).le
    change B⁻¹ * R i + _ ≤ _
    linarith only [h₁, h₂, cost_pos Δ]

theorem Control.next (h : Control Δ a b) (hd : 1/2 < Δ) (hz : radius z = 1/2) (i : Fin 2) :
    Control Δ (step hz i a) (Fin.cons 1 b : Fin (a.length+1) → ℝ) := by
  have hd' : 0 < Δ := by linarith
  have hk := cost_pos Δ
  have hm := mass_le hd' (show radius z ≤ 1 by rw [hz]; norm_num)
  have hs := shrink_decay hd
  have hs' := Real.rpow_nonneg shrink_pos.le Δ
  constructor
  · intro k
    change Fin (a.length+1) at k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp only [Fin.cons_succ]; exact h.pos j
  · intro k
    change Fin (a.length+1) at k
    cases k using Fin.cases with
    | zero => simp
    | succ j => simp only [Fin.cons_succ]; exact h.le j
  · simp only [step, Fin.sum_univ_succ, Fin.cons_zero, one_mul, Fin.cons_succ,
      Pi.smul_apply, mass_scale Δ shrink_pos, mul_left_comm (b _) (shrink ^ Δ),
      ← Finset.mul_sum]
    linarith only [hm, hs, mul_le_mul_of_nonneg_left h.total hs']
  · intro k
    change Fin (a.length+1) at k
    cases k using Fin.cases with
    | zero =>
      simp only [step, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, one_mul, edge_self hd', zero_add]
      have hnew : (∑ j, b j * edge Δ z (shrink • a.point j)) ≤ cost Δ * 2 := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h.total hk.le)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [mul_left_comm (cost Δ)]
        exact mul_le_mul_of_nonneg_left (edge_shrink hd' hz (a.inside j)) (h.pos j).le
      linarith only [hnew, mul_le_mul_of_nonneg_left hm hk.le]
    | succ k =>
      simp only [step, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        Pi.smul_apply, one_mul, edge_scale Δ shrink_pos, mass_scale Δ shrink_pos]
      have hnew := (edge_comm Δ (shrink • a.point k) z).le.trans
        (edge_shrink hd' hz (a.inside k))
      have hdec := mul_le_mul_of_nonneg_left hs
        (mul_nonneg hk.le (mass_nonneg Δ (a.point k)))
      linarith only [hnew, h.row k, hdec]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
