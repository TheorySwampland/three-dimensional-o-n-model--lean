module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Channel.Factor
import Mathlib.Tactic.Positivity

/-! The coefficient, slope and remainder bounds for a fixed
trigonometric table are chosen before the cell size. The site
dependence of the slot weights requires only a uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open UniqueCFT.Report (Law)
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A}

theorem Trigonometric.expansion (h : Trigonometric T) (mark : Fin 2 → A → ℝ)
    (hm : ∀ j c, |mark j c| ≤ 1) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C > (0:ℝ), ∀ {b : ℕ} (K : Reference.Channel b A) (Δ u : ℝ)
      (color : I → Fin 2) (w : I → ↥K.cell → ℝ),
      (∀ l i, |w l i| ≤ D) →
      (∀ l i, (∃ j, u * b < |((i.val j : ℤ) : ℝ)|) → w l i = 0) →
      (∀ y, K.rule y = T (fun l => ∑ i, (b:ℝ)^(Δ-3) * w l i * mark (color l) (y i))) →
      Expansion K mark Δ C u := by
  obtain ⟨Θ,_,o,a,v,ho,ha,he⟩ := h.common
  let W := fun θ => ∑ l, |v θ l| * D
  let B := ∑ θ, W θ
  let L := ∑ c, ∑ θ, ‖a c θ‖
  let C := max 1 (max L (max B (3*B^2)))
  have hc : 0 < C := lt_max_of_lt_left one_pos
  have hw (θ) : 0 ≤ W θ := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) hD
  have hb (θ) : W θ ≤ B := Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ θ)
  have hB : max B (3*B^2) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hc,fun {b} K Δ u color w hW hcut hK => ?_⟩
  let κ := (b:ℝ)^(Δ-3)
  let p (θ : Θ) (i : ↥K.cell) := Phase.slope color (v θ) (fun l => w l i)
  let r (θ : Θ) (i : ↥K.cell) := Phase.remainder color (v θ) (fun l => w l i) mark κ
  refine ⟨Θ,inferInstance,o,a,p,r,?_,ha,?_,?_,?_,?_,?_⟩
  · intro c
    have hL : ∑ θ, ‖a c θ‖ ≤ L := Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg fun θ _ => norm_nonneg (a j θ)) (Finset.mem_univ c)
    exact hL.trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro i
    exact Phase.vanishes color (v o) (fun l => w l i) mark κ (by simp [ho])
  · intro θ i j
    exact (Phase.slope_bound color (v θ) (fun l => w l i) (fun l => hW l i) j).trans
      ((hb θ).trans ((le_max_left _ _).trans hB))
  · intro θ i c
    refine (Phase.remainder_bound color (v θ) (fun l => w l i) mark κ
      (fun l => hW l i) hm c).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw θ) (hb θ) 2) (by norm_num)).trans
      ((le_max_right _ _).trans hB)
  · intro θ i hi
    exact Phase.vanishes color (v θ) (fun l => w l i) mark κ
      (fun l => by rw [hcut l i hi,mul_zero])
  · intro y c
    rw [hK,he]
    exact Finset.sum_congr rfl fun θ _ =>
      congrArg (a c θ * ·) (Phase.product color (v θ) mark κ w y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
