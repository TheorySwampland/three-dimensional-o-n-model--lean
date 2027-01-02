module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series
import Mathlib.Tactic.Positivity

/-! Each discounted row can be summed directly at a nearby sheet. A common bound on the measured table suffices for all widths, even when the row itself carries a weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ

open MeasureTheory
variable {P : Type} [MeasurableSpace P] {c : ℕ → ℝ}

def sampled (F : Frame κ) (T : F.Tables) (u : Wide) :=
  Flow.value F.cost F.period_pos T u.width

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem discounted (B : F.Quantity o (P × ℕ)) (b : Flow.Weight P)
    (hb : B.weight = b.pull Prod.fst measurable_fst)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) :
    ∀ᶠ T in 𝓝 o, ∀ (u : Wide) (p : P),
      HasSum (fun j => c j * B.form (sampled F T u) (p,j))
        (∫ j : ℕ, c j * B.form (sampled F T u) (p,j) ∂Measure.count) := by
  filter_upwards [B.eval] with T ht u p
  have he (j) : B.form (sampled F T u) (p,j) = B.map T (u,p,j) * b.level u p := by
    have hh := ht u (p,j)
    rw [hb] at hh
    exact hh.symm
  have hs : Summable fun j => c j * B.form (sampled F T u) (p,j) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (‖B.map T‖ * ‖b.level u p‖)) fun j => ?_
    rw [he,norm_mul,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (hc j)
      (mul_le_mul_of_nonneg_right (Table.norm_eval_le _ _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  rw [Flow.count_series hs.hasSum]
  exact hs.hasSum

theorem template_static :
    ∀ᶠ T in 𝓝 o, ∀ (u : Wide) (i l : κ),
      HasSum (fun j => F.release j * Boundary.level _ j
        (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map T)) (i,l))
        ((F.propagator s.ladder rfl s.climb rfl).form (sampled F T u) (i,l)) := by
  let A := Boundary.ladder s s.climb rfl
  have ha : A.weight = Flow.Weight.one.pull Prod.fst measurable_fst := rfl
  filter_upwards [discounted A Flow.Weight.one ha (Boundary.release_le F),A.eval] with T hh ht u i l
  refine (hh u (i,l)).congr_fun fun j => ?_
  have h := ht u ((i,l),j)
  rw [show A.weight = Flow.Weight.one by rfl,Flow.Weight.one_level,mul_one] at h
  have h₁ := Boundary.level_apply j (Boundary.slice _ u (A.map T)) (i,l)
  have h₂ := Boundary.slice_apply u (A.map T) ((i,l),j)
  exact congrArg (F.release j * ·) (h₁.trans (h₂.trans h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
