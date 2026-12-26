module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Row

/-! Uniform displacement choices and their absolute weights. The diagonal mass
is paid separately, even for a cell of side one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {r k : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b : ℝ}

def options (a : ℕ) := (Table.Smooth.box a).filter fun v => ∀ c, Even (v c)

def choices (d : Fin r → ℕ) := Fintype.piFinset fun i => options (d i)

theorem choices_step {z : Fin r → Site} (hz : z ∈ choices d) (i : Fin r) (c : Fin 3) :
    Even (z i c) ∧ |z i c| ≤ (d i:ℤ) := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (Fintype.mem_piFinset.mp hz i)
  exact ⟨h₂ c,Cumulant.Model.mem_box.mp h₁ c⟩

def feeAt (a : ℕ) (b : ℝ) (v : Site) : ℝ :=
  (if v = 0 then 1 else 0) + max 1 b / (a:ℝ)^3

theorem feeAt_nonneg (a : ℕ) (b : ℝ) (v : Site) : 0 ≤ feeAt a b v := by
  unfold feeAt; split <;> positivity

theorem feeAt_sum {a : ℕ} (ha : 1 ≤ a) : ∑ v ∈ options a, feeAt a b v ≤ 1 + 27 * max 1 b := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => feeAt_nonneg _ _ _).trans ?_
  rw [show (∑ v ∈ Table.Smooth.box a, feeAt a b v) = _ from
    sum_add_distrib (s := Table.Smooth.box a) (f := fun v => if v = 0 then (1:ℝ) else 0)
      (g := fun _ => max 1 b / (a:ℝ)^3),sum_ite_eq',sum_const,nsmul_eq_mul,Cumulant.Model.card_cube]
  refine add_le_add (by split <;> norm_num) ?_
  have ha₁ : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  push_cast
  have he : 2*(a:ℝ)+1 ≤ 3*a := by linarith
  calc _ ≤ (3*(a:ℝ))^3 * (max 1 b / (a:ℝ)^3) := by gcongr
    _ = _ := by field_simp; ring

def fees (d : Fin r → ℕ) (b : ℝ) (z : Fin r → Site) : ℝ :=
  ∏ i, feeAt (d i) b (z i)

theorem fees_nonneg (d : Fin r → ℕ) (b : ℝ) (z : Fin r → Site) : 0 ≤ fees d b z :=
  prod_nonneg fun _ _ => feeAt_nonneg _ _ _

theorem fees_sum (hd : ∀ i, 1 ≤ d i) :
    ∑ z ∈ choices d, fees d b z ≤ (1 + 27 * max 1 b)^r := by
  unfold choices fees
  rw [← prod_univ_sum _ (fun i v => feeAt (d i) b v)]
  refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => feeAt_nonneg _ _ _)
    (fun i _ => feeAt_sum (b := b) (hd i))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin]

theorem Stencil.product (h : Stencil o D d k b H) (x z : Fin r → Site) :
    |∏ i, H i (x i) (x i + z i)| ≤ fees d b z := by
  rw [abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  simpa [feeAt] using (h.local_row i).abs_le (x i) (x i + z i)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
