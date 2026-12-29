module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth.Menu
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Noise

/-! Finite continuous magnetic cylinders approximate all late predictions.
The index records a choice of magnetic test for each sample coordinate
and a common continuous reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation Stress.Fixed Stress.Fixed.Construction
open Planar.Recovery.Prediction (compare cost integrable_cost triangle)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {D : Set (Point 2)} {ν : ℕ → ProbabilityMeasure Ω}
    {S : LatticeFamily} {z a : ℕ → Spacing} {μ : FieldLaw 2}
    {A : ℕ → Set Site} {Tests : ℕ → (Ω → ℝ) → Prop}

theorem finite (hS : IsRawField S) (_ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law (ν i) S (fun _ => z i) (a i)) atTop (𝓝 μ))
    (hs : Moving.Net D ν S z a) (hp : Moving.Approximation ν D z a A Tests) :
    Moving.Finite D ν S z a A Tests := by
  classical
  intro d hd
  have he : 0 < d/4 := by positivity
  obtain ⟨U,m,C,noise,hU,hu,hC,hn,hw⟩ := hp _ he
  obtain ⟨e,he',hc⟩ := compare hn m he
  obtain ⟨I,hI,hi⟩ := hs U hU hu C (e/2) hC (half_pos he')
  let F (ω : Field 2) (j : I) := ω j.val
  have hF : Continuous F := continuous_pi fun j => continuous_eval_const j.val
  obtain ⟨ι,hι,g,hg,hm⟩ := menu h hF hn m he
  let E := (Fin m → ↥I) × ι
  let enum := (Fintype.equivFin E).symm
  let Y (j : E) : Moving.Cylinder D :=
    ⟨m,fun k => (j.1 k).val,fun k => hI _ (j.1 k).property,g j.2,hg j.2⟩
  refine ⟨Fintype.card E,Y ∘ enum,?_⟩
  filter_upwards [hw,hi,hm] with i hwi hii hmi V hV
  obtain ⟨Z,W,q,hZ,hrep,hq,hW⟩ := hwi V hV
  choose f hf hdist using fun k => hii W.sites W.inside (W.weight k) (W.bound k) (W.color k)
  let w (k : Fin m) : ↥I := ⟨f k,hf k⟩
  let X (ω : Field 2) := fun k => F ω (w k)
  let B (σ : Ω) := (z i).val • S (a i) σ
  have hX : Continuous X := continuous_pi fun k => continuous_eval_const (f k)
  have hB : Continuous B := (lattice_scaled hS (fun _ => z i)).continuous (a i)
  have hx := hX.comp hB
  let M := (ν i).toMeasure
  have hcost (k : Fin m) : (∫ σ, cost (W.signal σ k) (X (B σ) k) ∂M) < e := by
    have h₁ := (Signal.continuous_field W.sites (W.weight k) (W.color k))
    have h₂ := (continuous_eval_const (f k)).comp hB
    have h₃ := (h₁.sub h₂).abs.integrable_of_hasCompactSupport (μ := M) (.of_compactSpace _)
    exact (integral_mono (integrable_cost _ h₁.measurable h₂.measurable) h₃
      (fun _ => min_le_right ..)).trans_lt ((hdist k).trans_lt (half_lt_self he'))
  have hcomp := hc M W.continuous.measurable hx.measurable hcost q hq
  obtain ⟨j,hj⟩ := hmi w q hq
  let r := enum.symm (w,j)
  refine ⟨Z,r,hZ,hrep,?_⟩
  simp only [Function.comp_apply,r,Equiv.apply_symm_apply]
  have ht := (Gap.Report.smooth_test noise hq).comp hX.measurable
  have ht' : Gap.Report.Test (fun ω => g j (X ω)) 1 :=
    ⟨((g j).continuous.comp hX).measurable,fun _ => hg _ _⟩
  let P := (law (ν i) S (fun _ => z i) (a i)).toMeasure
  change (∫ ω, |Gap.Report.smooth noise q (X ω) - g j (X ω)| ∂P) ≤ d/4 + d/4 at hj
  have hj' : (∫ σ, |Gap.Report.smooth noise q (X (B σ)) - g j (X (B σ))| ∂M) ≤ d/4 + d/4 :=
    (integral_map (μ := M) hB.measurable.aemeasurable
      ((ht.integrable P).sub (ht'.integrable P)).abs.aestronglyMeasurable).symm.trans_le hj
  have hY := ((W.test (noise := noise) hq).integrable M)
  have hG := (ht.comp hB.measurable).integrable M
  have hG' := (ht'.comp hB.measurable).integrable M
  exact (triangle (hZ.integrable M) hY hG').trans
    ((add_le_add hW ((triangle hY hG hG').trans (add_le_add hcomp hj'))).trans (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
