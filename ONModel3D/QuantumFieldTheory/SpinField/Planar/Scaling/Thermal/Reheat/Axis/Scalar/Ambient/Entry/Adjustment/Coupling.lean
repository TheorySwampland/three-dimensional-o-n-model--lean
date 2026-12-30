module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Joint.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Adjustment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Step
import IsingI.Dilation
import UniqueCFT.Limit.Transport
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! Keep the magnetic realization while adjusting the mesh to an exact reciprocal scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Adjustment

section

open Critical Critical.Interaction Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Recovery.Plane.Embedding (vary)
open Heated.Exterior.Joint (moving)
open Recovery.Strong.Mesh (field)
open Root.Gaussian.Design (level level_pos fraction fraction_pos span span_physical)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {S : LatticeFamily} {Q : FieldLaw 2} {a z d u : ℕ → Spacing} {b : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {η c C : ℝ}

omit [IsProbabilityMeasure ρ] in
/-- Moving a lattice to a nearby coarser grid changes every field test by
an amount tending to zero in measure. -/
theorem dilate_cost (hS : IsRawField S) (h : Reheat.Realization S b d z Q)
    (hp : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (b i)).toMeasure)
    (hle : ∀ j, 1 ≤ (u j).val) (hu : Tendsto (fun j => (u j).val) atTop (𝓝 1))
    (heq : ∀ i, a i = Dilation.mesh (u i) (d i)) (f : SpinTest 2) :
    Tendsto (fun n => ∫ ξ, min 1 (dist (field S (fun _ => z n) (d n) (π n ξ) f)
      (field S (fun _ => z n) (a n) (π n ξ) f)) ∂ρ) atTop (𝓝 0) := by
  let L (j : ℕ) : RealTest →L[ℝ] RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space (u j))
  let I := ContinuousLinearMap.id ℝ RealTest
  have hl : Tendsto L atTop (𝓝 I) :=
    IsingI.tendsto_dilateTest (fun j => (u j).property) hle hu
  let B := insert I (Set.range L)
  let v (j : ℕ) : ↥B := ⟨L j, Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩
  let s : ↥B := ⟨I, Set.mem_insert _ _⟩
  have hv : Tendsto v atTop (𝓝 s) := tendsto_subtype_rng.mpr hl
  let T (ω : Field 2) (b : ↥B) : Field 2 :=
    assemble (fun i => (Critical.component i ω).comp b.val)
  have hc : Continuous (Function.uncurry T) := by
    have hb : Bornology.IsVonNBounded ℝ B := hl.isCompact_insert_range.isVonNBounded ℝ
    apply (continuous_assemble 2).comp
    exact continuous_pi fun i => (UniqueCFT.continuous_field_comp_bounded hb).comp
      (((Critical.component i).continuous.comp continuous_fst).prodMk continuous_snd)
  have he (ω : Field 2) : T ω s = ω := assemble_component ω
  have hj (j : ℕ) (ω : Field 2) : T ω (v j) = ω.comp (Dilation.pull (u j)) :=
    assemble_component (ω.comp (Dilation.pull (u j)))

  let A (p : ℝ × ↥B) (ω : Field 2) := min 1 (dist (ω f) (p.1 * T ω p.2 f))
  have hA : Continuous (fun p : Field 2 × (ℝ × ↥B) => A p.2 p.1) :=
    continuous_const.min (((continuous_eval_const f).comp continuous_fst).dist
      ((continuous_fst.comp continuous_snd).mul
        ((continuous_eval_const f).comp (hc.comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))))))
  have h₀ : Tendsto (fun n => ((u n).val^3,v n)) atTop (𝓝 ((1:ℝ),s)) := by
    simpa only [one_pow] using (hu.pow 3).prodMk_nhds hv
  have hB (p ω) : ‖A p ω‖ ≤ 1 :=
    (Real.norm_of_nonneg (le_min zero_le_one dist_nonneg)).trans_le (min_le_left _ _)
  have ht := Heated.Exterior.Joint.moving h.field.1 h₀ (F := A) hA hB
  have hz : (∫ ω, A (1,s) ω ∂Q.toMeasure) = 0 := by simp [A,he]
  rw [hz] at ht
  refine ht.congr fun n => ?_
  have hm : MeasurePreserving (field S (fun _ => z n) (d n) ∘ π n)
      ρ (law (XY.freeState (b n)) S (fun _ => z n) (d n)).toMeasure := by
    have h : MeasurePreserving (field S (fun _ => z n) (d n)) (XY.freeState (b n)).toMeasure
        (law (XY.freeState (b n)) S (fun _ => z n) (d n)).toMeasure :=
      ⟨(lattice_scaled hS (fun _ => z n) (d n)).1,rfl⟩
    exact h.comp (hp n)
  have ha : Continuous (A ((u n).val^3,v n)) := hA.comp (continuous_id.prodMk continuous_const)
  rw [← hm.map_eq,integral_map hm.measurable.aemeasurable ha.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  rw [heq n]
  simp only [A,hj,field,Function.comp_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul,
    Dilation.raw hS,mul_left_comm]

end

section

open Critical Critical.Interaction Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Recovery.Plane.Embedding (vary)
open Heated.Exterior.Joint (moving)
open Recovery.Strong.Mesh (field)
open Root.Gaussian.Design (level level_pos fraction fraction_pos span span_physical)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {S : LatticeFamily} {Q : FieldLaw 2} {a z d u : ℕ → Spacing} {b : ℕ → Length.Band}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {η c C : ℝ}

theorem coupling (r : Surface.Realization ρ b Q π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hd : Reheat.Realization S b d z Q)
    (hle : ∀ i, (d i).val ≤ (a i).val)
    (ht : Tendsto (fun i => (a i).val / (d i).val) atTop (𝓝 1)) :
    Surface.Realization ρ b Q π G (fun i => field S (fun _ => z i) (d i)) := by
  have hm (i : ℕ) : Measurable (field S (fun _ => z i) (d i)) :=
    (lattice_scaled hS (fun _ => z i) (d i)).1
  refine ⟨r.mesh,r.field,hm,fun f => ?_⟩
  let u (i : ℕ) : Spacing := ⟨(a i).val / (d i).val,div_pos (a i).property (d i).property⟩
  have h₁ (i : ℕ) : 1 ≤ (u i).val := (one_le_div (d i).property).mpr (hle i)
  have he (i : ℕ) : a i = Dilation.mesh (u i) (d i) :=
    Subtype.ext (div_mul_cancel₀ _ (d i).property.ne').symm
  refine vary (r.limit f) ?_ (dilate_cost hS hd r.mesh h₁ ht he f)
  intro n
  have hp := (r.mesh n).measurable
  have hx : Measurable (fun w : Field 2 => w f) := (continuous_eval_const f).measurable
  exact measurable_const.min
    ((hx.comp ((hm n).comp hp)).dist (hx.comp ((r.measurable n).comp hp)))

omit [IsProbabilityMeasure ρ] in
theorem restrict (r : Surface.Realization ρ b Q π G (fun i => field S (fun _ => z i) (a i)))
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Surface.Realization ρ (b ∘ k) Q (π ∘ k) G (fun i => field S (fun _ => z (k i)) (a (k i))) :=
  ⟨fun n => r.mesh (k n),r.field,fun n => r.measurable (k n),fun f => (r.limit f).comp hk⟩

theorem row (h : Reheat.Realization S b a z Q)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Reheat.Realization S (b ∘ k) (a ∘ k) (z ∘ k) Q := by
  refine ⟨h.fine.comp hk,h.mass.comp hk,h.unit.comp hk,h.field.1.comp hk,fun m f => ?_⟩
  obtain ⟨hi,hj,ht⟩ := h.field.2 m f
  exact ⟨hi,fun n => hj (k n),ht.comp hk⟩

def adjusted (a : Spacing) (j : ℕ) := mesh (Root.Gaussian.Design.level a (j+1))

theorem adjusted_le (a : Spacing) (j : ℕ) : (adjusted a j).val ≤ a.val := by
  rw [adjusted,mesh_val (level_pos _ _)]
  have ha := a.property
  rw [← inv_le_inv₀ ha (inv_pos.mpr (Nat.cast_pos.mpr (level_pos a (j+1)))),inv_inv]
  refine (Nat.lt_floor_add_one a.val⁻¹).le.trans ?_
  have hh : ⌊a.val⁻¹⌋₊ + 1 ≤ Root.Gaussian.Design.level a (j+1) := by unfold Root.Gaussian.Design.level meshRadius; omega
  exact_mod_cast hh

theorem adjusted_limit (ha : Vanishing a) (j : ℕ) :
    Tendsto (fun n => (a n).val / (adjusted (a n) j).val) atTop (𝓝 1) := by
  have h := (span_physical ha (j+1)).div_const (fraction (j+1))
  rw [div_self (fraction_pos _).ne'] at h
  refine h.congr fun n => ?_
  rw [adjusted,mesh_val (level_pos _ _),div_inv_eq_mul,span,← mul_assoc,
    mul_div_cancel_right₀ _ (fraction_pos _).ne']

theorem adjusted_exact (a : Spacing) (j : ℕ) :
    (adjusted a j).val * span a (j+1) = fraction (j+1) := by
  rw [adjusted,mesh_val (level_pos _ _),span,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr (level_pos _ _)).ne']

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Entry.Adjustment
end
