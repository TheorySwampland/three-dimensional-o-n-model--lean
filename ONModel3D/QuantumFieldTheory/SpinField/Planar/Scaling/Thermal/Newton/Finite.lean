module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Independence
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-! The graph response is an exact quotient of free expectations.
First send the volume to infinity at fixed mesh and temperature. This
retains the bound at the original dyadic radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Planar.Current (standardCurvature)
open Planar.Current.Twist (graph latticeCross latticeCross_eq_mean exp_exchange)
open scoped Topology

private theorem free_eq (β : Band) (Ω : Finset Site) {F : SpinConfiguration 2 → ℝ}
    (hF : Continuous F) :
    (∫ σ, F σ ∂(XY.freeLaw β Ω).toMeasure) =
      finiteExpectation β Ω 0 (fun η => F (fillRegion Ω XY.aligned η)) :=
  integral_volumeLaw β Ω 0 XY.aligned ⟨F,hF⟩

theorem finite_eq {f g : RealTest} (hs : Separated f g) (β : Band) (j : ℕ)
    (t : ℝ) {Ω : Finset Site} (hΩ : box (12 * 2 ^ j) ⊆ Ω) :
    latticeCross Ω β (source β j t Ω f) (source β j t Ω g) =
      t ^ 2 * (∫ σ, tilted f g t (fieldAt β j σ) ∂(XY.freeLaw β Ω).toMeasure) /
        (∫ σ, weight f g t (fieldAt β j σ) ∂(XY.freeLaw β Ω).toMeasure) := by
  let F := source β j t Ω f
  let G := source β j t Ω g
  let X (η : Pattern 2 Ω) := fieldAt β j (fillRegion Ω XY.aligned η)
  let H := Stiffness.Slab.act (N := 2) 0 (graph Ω).left (graph Ω).right
    (fun _ => (β : ℝ)) (F + G)
  have hf (x) (hx : f x ≠ 0) : ‖x‖ ≤ 12 := (hs.near x hx).trans (by norm_num)
  have hg (x) (hx : g x ≠ 0) : ‖x‖ ≤ 12 := (hs.far x hx).2
  have ha (x) (hx : (f + g) x ≠ 0) : ‖x‖ ≤ 12 := by
    by_cases hz : f x = 0
    · exact hg x (by simpa only [add_apply,hz,zero_add] using hx)
    · exact hf x hz
  have hd (η : Pattern 2 Ω) :
      Real.exp (H η) = weight f g t (X η) * ONModel3D.weight β Ω 0 η := by
    dsimp only [H,F,G]
    rw [Stiffness.Slab.act, Real.exp_add, exp_exchange, ← source_add,
      projection_source β j t hΩ ha, mul_comm]
    rfl
  have hn (η : Pattern 2 Ω) :
      LeeYang.projection F 1 η * LeeYang.projection G 1 η * Real.exp (H η) =
        t ^ 2 * (tilted f g t (X η) * ONModel3D.weight β Ω 0 η) := by
    rw [hd]
    dsimp only [F,G,X,tilted]
    rw [projection_source β j t hΩ hf, projection_source β j t hΩ hg]
    ring
  have hT : Continuous (fun σ => tilted f g t (fieldAt β j σ)) :=
    (tilted_continuous f g t).comp (continuous_fieldAt β j)
  have hW : Continuous (fun σ => weight f g t (fieldAt β j σ)) :=
    (weight_continuous f g t).comp (continuous_fieldAt β j)
  rw [free_eq β Ω hT, free_eq β Ω hW, latticeCross_eq_mean]
  change LeeYang.mean H (fun η => LeeYang.projection F 1 η * LeeYang.projection G 1 η) = _
  rw [LeeYang.mean, LeeYang.partition, show (fun η =>
    LeeYang.projection F 1 η * LeeYang.projection G 1 η * Real.exp (H η)) = _
      from funext hn, integral_const_mul]
  simp only [hd, finiteExpectation]
  rw [← mul_div_assoc, div_div_div_cancel_right₀
    (StatisticalMechanics.partition_pos (N := 2) β Ω 0).ne']

private theorem free_limit (β : Band) (j : ℕ) {F : Field 2 → ℝ}
    (hF : Continuous F) :
    Tendsto (fun Ω => ∫ σ, F (fieldAt β j σ) ∂(XY.freeLaw β Ω).toMeasure) atTop
      (𝓝 (∫ ω, F ω ∂(row β j).toMeasure)) := by
  have hl : Tendsto (fun Ω => XY.freeLaw β Ω) atTop (𝓝 (XY.freeState β)) :=
    XY.tendsto_freeLaw (in_band β.property).1.le (fun T => eventually_ge_atTop T)
  have hc := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hF.comp (continuous_fieldAt β j)⟩ : C(SpinConfiguration 2, ℝ))
  change Tendsto _ _ (𝓝 (∫ ω, F ω ∂((XY.freeState β).map (fieldAt β j)).toMeasure))
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fieldAt β j).measurable.aemeasurable hF.aestronglyMeasurable]
  exact (hc.tendsto _).comp hl

theorem row_bound {f g : RealTest} (hs : Separated f g) (β : Band) {j : ℕ}
    (hj : 2 ≤ 2 ^ j) {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * (∫ ω, tilted f g t ω ∂(row β j).toMeasure) ≤
      6 * standardCurvature (2 ^ j) * (∫ ω, weight f g t ω ∂(row β j).toMeasure) := by
  refine le_of_tendsto_of_tendsto
    ((free_limit β j (tilted_continuous f g t)).const_mul _)
    ((free_limit β j (weight_continuous f g t)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop (box (12 * 2 ^ j))] with Ω hΩ
  have hb := source_bound hs β hj ht Ω
  rw [finite_eq hs β j t hΩ] at hb
  have hi : Integrable (fun σ => weight f g t (fieldAt β j σ)) (XY.freeLaw β Ω).toMeasure :=
    ((weight_continuous f g t).comp (continuous_fieldAt β j)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  exact (div_le_iff₀ (integral_exp_pos hi)).mp hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton
