module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.PeriodData
import Mathlib.Tactic.Linarith

/-! Present the magnetic data to the period selection theorem once the response has been detected by any linear probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter MeasureTheory Chart
open Residue.ReferenceData (Compatible)
open Selection.Path (Operator)
open scoped Topology

namespace Frame.Solvable

variable {κ ι : Type} [Fintype κ] [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r : ℕ}
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} (s : F.Solvable ι N r o V)
    {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : X → Table.Map F.Tone} {D : Table.Map F.Tone →L[ℝ] E} {J₀ : (Fin r → ℝ) ≃L[ℝ] E}
    {β : Wide} {γ δ : ℝ}

include s in
theorem nonempty : Nonempty κ := by
  by_contra hn
  let _ : IsEmpty κ := not_nonempty_iff.mp hn
  obtain ⟨y,hy⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp s.empty).2 (fun _ => 1)
  have he := congrFun hy (.inr 0)
  rw [border_lower,Finset.sum_of_isEmpty] at he
  exact zero_ne_one he

theorem presentation [Nonempty κ] (hβ : β.val < γ) (hδ : 0 < δ) (hu : γ+2*δ ≤ 1)
    (hz : Z 0 = F.slice o β.width)
    (hD : D.comp (s.flow β.val γ (F.slice o β.width)) = J₀.toContinuousLinearMap) :
    let v : Wide := ⟨γ+δ,by constructor <;> linarith only [β.nonneg,hβ,hδ,hu]⟩
    ∃ (w : Fin r → F.Tone) (J : (Fin r → ℝ) ≃L[ℝ] (Fin r → ℝ))
      (e : Chart.Equation (Z 0) (Fin r → ℝ) (Variables ι r) (Variables ι r))
      (I : Path.Move.Insertion (Measure.count : Measure ℕ) (Z 0)
        (F.widen β.val γ) e.period (s.flow β.val γ) 0)
      (op : Operator (Fin r → ℝ) (fun _ => Table.Map F.Tone)),
      (entries (fun _ => 1) w).comp (s.flow β.val γ (Z 0)) = J.toContinuousLinearMap ∧
      e.map = (s.equationAt v).map ∧ e.base = (s.equationAt v).base ∧
      e.last = (s.equationAt v).last ∧
      (∀ x, e.rhs x = (s.equationAt v).rhs (F.widen β.val v.val x)) ∧
      (∀ᶠ x in 𝓝 (Z 0), I.full x = s.flow β.val γ x) ∧
      AnalyticAt ℝ (s.flow β.val γ) (Z 0) ∧ (∃ C, op.Bounds C) ∧
      ∀ᶠ x in 𝓝 (Z 0), Compatible (Layer.calibrated
        (spaces (β := β.val) (β' := γ) F.size F.size_nonneg F.measurable_tone hδ.le w Z)
        J (s.flow β.val γ) e.period) op x := by
  intro v
  obtain ⟨w,J,hJ⟩ := select_of_detector hD
  obtain ⟨ρ,K,R,hK,hR,_⟩ := s.exists_response
  have ha : (entries (fun _ => 1) w).comp (R.map β.val γ (F.slice o β.width)) =
      J.toContinuousLinearMap := by rw [hR,hJ]
  have ht := R.package_last β.nonneg hβ hδ hu hK ha (s.equationAt v) hz
  rw [hR] at ht
  obtain ⟨e,I,op,ht⟩ := ht
  exact ⟨w,J,e,I,op,by rw [hz,hJ],ht⟩

end Frame.Solvable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
