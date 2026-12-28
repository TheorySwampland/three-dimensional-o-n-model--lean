module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scale.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform normalization of the field by the measured coordinates.
Inverting the coordinate map occurs in one fixed operator space,
independently of both scale parameters. Only the unprojected field
uses the reciprocal of the gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Set Chart Selection.Scale

variable {X G E ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ → Type} [∀ a, NormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {ρ K : ℝ} (o : ∀ a, T a) (J : G ≃L[ℝ] E)
    (P : ∀ a, T a → G →L[ℝ] E) (Y : ∀ b a, T a → G →L[ℝ] T b)

variable [CompleteSpace G]

theorem back_analytic : AnalyticAt ℝ (back J) J.toContinuousLinearMap := by
  exact inverse_analytic (o := J.toContinuousLinearMap) (A := id) (P := ContinuousLinearMap.id ℝ E)
    (J := J) analyticAt_id rfl

omit [CompleteSpace G] in
theorem enlarge {f : X → G} {z : X} {L : ℝ} (h : Majorant f z ρ K) (hl : K ≤ L) :
    Majorant f z ρ L := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun n => (he n).trans hl⟩

variable [∀ a, CompleteSpace (T a)]

theorem control (hρ : 0 < ρ)
    (hp : ∀ a ∈ Ioc (0:ℝ) 1, Majorant (P a) (o a) ρ K ∧ P a (o a) = J.toContinuousLinearMap)
    (hy : ∀ b ∈ Ioc (0:ℝ) 1, ∀ a ∈ Ioo 0 b,
      Majorant (Y b a) (o a) ρ (K/(b-a)) ∧ ‖Y b a (o a)‖ ≤ K/(b-a)) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ ∀ a b, 0 < a → a < b → b ≤ 1 →
      Geometric (response J P Y b a) (o a) L (M/(b-a)) := by
  let C := max K 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨A,B,hA,hB,hu⟩ := uniform hρ hC (back_analytic J)
  let L := max A (max 1 (2*ρ)⁻¹)
  have hl : 1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hr : (2*ρ)⁻¹ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hl' : 0 < L := zero_lt_one.trans_le hl
  refine ⟨2*L,C*B,by positivity,by positivity,fun a b ha hab hb => ?_⟩
  obtain ⟨h₁,h₂⟩ := hp a ⟨ha,hab.le.trans hb⟩
  obtain ⟨h₃,h₄⟩ := hy b ⟨ha.trans hab,hb⟩ a ⟨ha,hab⟩
  have hv := (hu (P a) (o a) h₂ (enlarge h₁ (le_max_left _ _))).increase
    hA.le hB.le (le_max_left A (max 1 (2*ρ)⁻¹)) le_rfl
  have hg : 0 < b-a := sub_pos.mpr hab
  have hk : K/(b-a) ≤ C/(b-a) := div_le_div_of_nonneg_right (le_max_left _ _) hg.le
  have hw := of_majorant (enlarge h₃ hk) (h₄.trans hk) hρ hl hr
  have he := hw.product hv hl'.le (div_pos hC' hg).le hB.le
    (ContinuousLinearMap.compL ℝ E G (T b)) (ContinuousLinearMap.norm_compL_le ℝ E G (T b))
  rw [div_mul_eq_mul_div] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
