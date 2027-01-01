module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Gram

/-! Continue the full inverse matrix with a uniform bound for its entries, keeping the matrix evaluated on the given real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension

open Filter Metric Finset
open scoped Classical Topology

variable {r s : ℝ} {z : ℂ} {x : ℝ}

open Network.Flow.Mark Matrix
open Scaling.Selection.Letter.Period.Magnetic.Print (change change_entry entries_apply)

variable {κ : Type} [Fintype κ] {D : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)}

def coordinate (i j : κ) : ((κ → ℝ) →L[ℝ] κ → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (κ → ℝ) (Pi.single j 1))

theorem coordinate_le (i j : κ) : ‖coordinate i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
  rw [one_mul]
  have hp : ‖(Pi.single j (1:ℝ) : κ → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
    by_cases h : k = j
    · rw [h,Pi.single_eq_same,norm_one]
    rw [Pi.single_eq_of_ne h,norm_zero]
    exact zero_le_one
  exact (norm_le_pi_norm (T (Pi.single j 1)) i).trans
    ((T.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hp))

theorem matrix (h : AnalyticAt ℝ D 0) :
    ∃ r > (0:ℝ), ∃ C ≥ (1:ℝ), C = ‖D 0‖ + 1 ∧ ∀ s > (0:ℝ), s ≤ r →
      ∃ U : Module.End (Curve s) (κ → Curve s),
        (∀ x : ℝ, |x| < s → change (read x).toRingHom U = (D x).toLinearMap) ∧
        ∀ z ∈ domain s, ∀ i j : κ, ‖point z (Book.entry U i j)‖ ≤ C := by
  obtain ⟨r,hr,C,hC,heC,hq⟩ := readings h
  choose f hf hb using fun i j : κ => hq (coordinate i j)
  refine ⟨r,hr,C,hC,heC,fun s hs hsr => ?_⟩
  let U := (Matrix.of fun i j => narrow hs hsr (f i j)).mulVecLin
  have he (i j : κ) : Book.entry U i j = narrow hs hsr (f i j) := by
    dsimp only [U]
    rw [Book.entry,mulVecLin_apply,mulVec_single_one]
    rfl
  refine ⟨U,fun x hx => ?_,fun z hz i j => ?_⟩
  · have ht : Book.entry (change (read x).toRingHom U) = Book.entry (D x).toLinearMap := by
      funext i j
      rw [change_entry,he]
      exact (narrow_read hs hsr _ hx).trans (hf i j x (hx.trans_le hsr))
    apply LinearMap.ext
    intro y
    rw [← entries_apply,← entries_apply (D x).toLinearMap,ht]
  rw [he,narrow_point hs hsr _ hz]
  exact (hb i j z (ball_subset_ball hsr hz)).trans
    (mul_le_of_le_one_left (zero_le_one.trans hC) (coordinate_le i j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
end
