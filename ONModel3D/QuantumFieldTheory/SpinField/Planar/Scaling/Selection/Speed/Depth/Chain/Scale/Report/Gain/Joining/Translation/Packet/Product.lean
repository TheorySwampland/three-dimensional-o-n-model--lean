module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Jet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A fixed-order bound for the two finite Taylor tables and the telescoping error in their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open scoped Classical Topology

open Filter Metric
variable {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

structure JetPair (k : ℕ) (E B : ℝ) (f g : ℂ → ℂ) : Prop where
  nonneg : 0 ≤ B
  first : AnalyticAt ℂ f 0
  second : AnalyticAt ℂ g 0
  cap : ∀ i ≤ k, ‖coeff f i‖ ≤ B ∧ ‖coeff g i‖ ≤ B ∧ ‖coeff f i - coeff g i‖ ≤ B*E

theorem product_cap (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ∀ j ≤ k, ‖coeff f j‖ ≤ B)
    (hy : ∀ j ≤ k, ‖coeff g j‖ ≤ C) (hi : i ≤ k) :
    ‖coeff (f*g) i‖ ≤ 2*(k+1:ℝ)*B*C := by
  rw [coeff_mul hf hg]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun j hj => ?_ : ∀ j ∈ range (i+1), ‖coeff f j * coeff g (i-j)‖ ≤ B*C)).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul (hx _ (by have := mem_range.mp hj; omega)) (hy _ (by omega)) (norm_nonneg _) hB
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,← mul_assoc]
  gcongr
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hi,Nat.cast_nonneg (α := ℝ) k]

theorem JetPair.mul (h : JetPair k E B f g) (h' : JetPair k E C f' g') (he : 0 ≤ E) :
    JetPair k E (2*(k+1:ℝ)*B*C) (f*f') (g*g') := by
  have hB := h.nonneg
  have hC := h'.nonneg
  refine ⟨by positivity,h.first.mul h'.first,h.second.mul h'.second,fun i hi => ?_⟩
  refine ⟨product_cap h.first h'.first hB hC (fun j hj => (h.cap j hj).1)
    (fun j hj => (h'.cap j hj).1) hi,product_cap h.second h'.second hB hC
      (fun j hj => (h.cap j hj).2.1) (fun j hj => (h'.cap j hj).2.1) hi,?_⟩
  rw [coeff_mul h.first h'.first,coeff_mul h.second h'.second,← sum_sub_distrib]
  have hh (j) (hj : j ∈ range (i+1)) :
      ‖coeff f j * coeff f' (i-j) - coeff g j * coeff g' (i-j)‖ ≤ 2*B*C*E := by
    obtain ⟨h₁,_,h₃⟩ := h.cap j (by have := mem_range.mp hj; omega)
    obtain ⟨_,h₂,h₄⟩ := h'.cap (i-j) (by omega)
    rw [show coeff f j * coeff f' (i-j) - coeff g j * coeff g' (i-j) =
      coeff f j * (coeff f' (i-j) - coeff g' (i-j)) +
        (coeff f j - coeff g j) * coeff g' (i-j) by ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul h₁ h₄ (norm_nonneg _) hB)
      (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity))).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hi) (1:ℝ))
    (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
