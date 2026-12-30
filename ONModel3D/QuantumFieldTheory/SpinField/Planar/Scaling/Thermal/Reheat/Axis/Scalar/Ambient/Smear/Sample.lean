module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Passage.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Space

/-! Convergence of magnetic polynomial probes in the thermal coupling, without bounds on point values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Rotation (probes probes_bump radius_pos radius_tendsto)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Root (entry relative)
open Root.Gaussian (Design)
open Root.Gaussian.Work (move entry_move continuous_move)
open Root.Forecast (quadrature_tensor)
open Reheat.Integral (tests)
open Collision (cell rounded)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n j : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest} {y : Config 2 n} {x : Point 2}
    {u : ℕ → Site} {i t : Fin 3} {V : ℝ} {d : Design}

open Recovery.Strong.Mesh (field)
open Recovery.Plane.Transport (embed embedded tendsto_iff)
open Equator.Rigid.Special.Axis.Divergence.Field (vector vector_ae)
open Entry.Passage (mesh_law vector_limit)
open Stress.Shear.Net.Law.Limit (Stage)
open scoped OnePoint

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (c : Surface.Realization ρ b Q π G (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)

include c hS h

theorem smooth_limit (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Tendsto (fun k => embed (mesh_law c hS k)
      (magnetic (law (XY.freeState (b k)) S (fun _ => z k) (a k)) l f))
      atTop (𝓝 (embed c.field (magnetic Q l f))) := by
  let p (k) := field S (fun _ => z k) (a k) ∘ π k
  let P (k) := law (XY.freeState (b k)) S (fun _ => z k) (a k)
  let τ i := componentTest (N := 2) (l i) (f i)
  let Y (w : Field 2) := ∏ i, w (τ i)
  let X (w : Field 2) := fun i => w (τ i)
  have hX : Measurable X := Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have hY : Measurable Y := Finset.measurable_fun_prod _ fun _ _ => (continuous_eval_const _).measurable
  have hs : Integrable (fun w => Y w ^ 2) Q.toMeasure ∧
      (∀ k, Integrable (fun w => Y w ^ 2) (P k).toMeasure) ∧
      Tendsto (fun k => ∫ w, Y w ^ 2 ∂(P k).toMeasure) atTop (𝓝 (∫ w, Y w ^ 2 ∂Q.toMeasure)) := by
    simpa only [mixedMoment,Fin.prod_univ_add,Fin.append_left,Fin.append_right,sq,Y,P] using
      h.field.2 _ (Fin.append τ τ)
  have hm (k : ℕ) : MemLp Y 2 (P k).toMeasure :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr (hs.2.1 k)
  have hn : MemLp Y 2 Q.toMeasure :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr hs.1
  have hp (k : ℕ) : MeasurePreserving (p k) ρ (P k).toMeasure := mesh_law c hS k
  refine (tendsto_iff (fun k => embedded (hp k) (vector_ae (hm k)))
    (embedded c.field (vector_ae hn))).mpr ?_
  have hV : TendstoInMeasure ρ (fun k => Y ∘ p k) atTop (Y ∘ G) :=
    vector_limit (X := fun k => X ∘ p k) (Y := X ∘ G)
      (F := fun _ x => ∏ i, x i) (continuous_finsetProd _ fun i _ =>
        (continuous_apply i).comp continuous_snd) (fun k => hX.comp (hp k).measurable)
      (fun i => c.limit (τ i))
  have hm' (k : ℕ) := (hm k).comp_measurePreserving (hp k)
  have hn' := hn.comp_measurePreserving c.field
  refine ⟨hn',hm',Equator.Rigid.Special.Axis.Margin.integral_sq_sub_tendsto hm' hn' hV ?_⟩
  have hchange {H : Ξ → Field 2} {μ : Measure (Field 2)} (hH : MeasurePreserving H ρ μ) :
      (∫ ξ, Y (H ξ) ^ 2 ∂ρ) = ∫ w, Y w ^ 2 ∂μ := by
    rw [← hH.map_eq, integral_map hH.measurable.aemeasurable (hY.pow_const 2).aestronglyMeasurable]
  simp only [Function.comp_apply]
  rw [hchange c.field]
  exact hs.2.2.congr fun k => (hchange (hp k)).symm

omit [IsProbabilityMeasure ρ] in
theorem sample_inner (l : Fin n → Fin 2) (f : Fin n → RealTest)
    {W : SpinConfiguration 2 → ℝ} (hw : Continuous W) (k : ℕ) :
    ⟪embed (c.mesh k) (vector (XY.freeState (b k)).toMeasure W),
     embed (mesh_law c hS k) (magnetic (law (XY.freeState (b k)) S (fun _ => z k) (a k)) l f)⟫_ℝ =
      sample S (b k) (a k) (z k) l f W := by
  let τ i := componentTest (N := 2) (l i) (f i)
  let Y (w : Field 2) := ∏ i, w (τ i)
  have hY : Continuous Y := continuous_finsetProd _ fun _ _ => continuous_eval_const _
  have hm : MemLp Y 2 (law (XY.freeState (b k)) S (fun _ => z k) (a k)).toMeasure := by
    refine (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr ?_
    simpa only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,sq,Y] using
      (h.field.2 _ (Fin.append τ τ)).2.1 k
  let F := field S (fun _ => z k) (a k)
  have hX := embedded (c.mesh k) (vector_ae (hw.memLp_of_hasCompactSupport
    (p := 2) (.of_compactSpace _)))
  have hz := embedded (mesh_law c hS k) (vector_ae hm)
  let R (σ) := W σ * Y (F σ)
  have hR : Measurable R := hw.measurable.mul (hY.measurable.comp (c.measurable k))
  change _ = ∫ σ, R σ ∂(XY.freeState (b k)).toMeasure
  rw [L2.inner_def]
  conv_rhs => rw [← (c.mesh k).map_eq,
    integral_map (c.mesh k).measurable.aemeasurable hR.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hX,hz] with ξ h₁ h₂
  exact (Real.inner_apply _ _).trans (congrArg₂ (· * ·) h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Smear
end
