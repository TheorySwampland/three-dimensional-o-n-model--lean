module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Dilation

/-!
# Reading a fixed pair of windows at a coarser spacing

The spacing is divided by a small length ρ. The windows move away by the
same factor. Their raw sums agree exactly, up to the cell volume and the
two magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT Stress
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress.Shear.Net.Pair (Far Supported)
open Scaling.Dilation (probe)
open QFTInfra.Field.CorrelationFunction
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ ε : ℝ} {ρ a b : Spacing}
    {f g : RealTest}

theorem probe_apply (ρ : Spacing) (f : RealTest) (v : Point 2) : probe ρ f v = f (ρ.val • v) := rfl

theorem probe_support (ρ : Spacing) (f : RealTest) {v : Point 2} (hv : v ∈ tsupport ⇑(probe ρ f)) :
    ρ.val • v ∈ tsupport ⇑f := by
  have hc : Continuous fun v : Point 2 => ρ.val • v := by fun_prop
  exact closure_minimal (s := Function.support ⇑(probe ρ f))
    (t := (fun v : Point 2 => ρ.val • v) ⁻¹' tsupport ⇑f)
    (fun u hu => subset_tsupport f hu) ((isClosed_tsupport _).preimage hc) hv

theorem probe_compact (ρ : Spacing) (hf : HasCompactSupport ⇑f) : HasCompactSupport ⇑(probe ρ f) :=
  hf.comp_homeomorph (Scaling.Dilation.space ρ).toHomeomorph

theorem Above.probe (hf : Above f) (ρ : Spacing) : Above (probe ρ f) := by
  refine ⟨probe_compact ρ hf.1, fun y hy => ?_⟩
  have h : 0 < ρ.val * y 0 := hf.2 _ (probe_support ρ f hy)
  exact pos_of_mul_pos_right h (le_of_lt ρ.property)

theorem probe_mass (ρ : Spacing) (f : RealTest) :
    (∫ y, |probe ρ f y|) = (ρ.val ^ 3)⁻¹ * ∫ y, |f y| := by
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (Point 2))
    (fun y => |f y|) ρ.val (hR := le_of_lt ρ.property)
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [hd, smul_eq_mul] at h
  exact h

theorem sampled_zoom (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (i : Fin (2 : ℕ+)) (f : RealTest) (σ : SpinConfiguration 2) :
    sampled z S b σ (componentTest i f) =
      (z b).val / (z a).val * ρ.val ^ 3 * sampled z S a σ (componentTest i (probe ρ f)) := by
  have h₁ := (hS b).2 σ (componentTest i f)
  have h₂ := ((hS a).2 σ (componentTest i (probe ρ f))).mul_left (ρ.val ^ 3)
  have he : S b σ (componentTest i f) = ρ.val ^ 3 * S a σ (componentTest i (probe ρ f)) := by
    refine h₁.unique (h₂.congr_fun fun x => ?_)
    have hp : (fun k => b.val * (x k : ℝ)) = ρ.val • fun k => a.val * (x k : ℝ) := by
      funext k
      rw [Pi.smul_apply, smul_eq_mul, h, mul_assoc]
    rw [componentTest_apply, componentTest_apply, probe_apply, hp, h]
    ring
  change (z b).val • S b σ (componentTest i f) = _ * ((z a).val • S a σ (componentTest i (probe ρ f)))
  rw [he, smul_eq_mul, smul_eq_mul]
  have hz := (z a).property.ne'
  field_simp

theorem crossed_zoom (hS : IsRawField S) (z : Spacing → Spacing) (h : b.val = ρ.val * a.val)
    (f g : RealTest) (σ : SpinConfiguration 2) :
    crossed f g (sampled z S b σ) = ((z b).val / (z a).val * ρ.val ^ 3) ^ 2 *
      crossed (probe ρ f) (probe ρ g) (sampled z S a σ) := by
  simp only [crossed, sampled_zoom hS z h]
  ring

/-- The radius of a ball which contains the reference cube. -/
def cubeRadius : Spacing := ⟨7 / 4, by norm_num⟩

theorem cube_ball {y : Point 2} (hy : y ∈ cube) : radius (y - cubeCenter) < 7 / 4 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hy
  rw [radius, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
  have e₀ : (y - cubeCenter) 0 = y 0 + 2 := by simp [cubeCenter]
  have e₁ : (y - cubeCenter) 1 = y 1 := by simp [cubeCenter]
  have e₂ : (y - cubeCenter) 2 = y 2 := by simp [cubeCenter]
  rw [e₀, e₁, e₂]
  have s₀ : (y 0 + 2) ^ 2 < 1 := by nlinarith
  have s₁ : y 1 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h₃
  have s₂ : y 2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr h₄
  norm_num
  linarith

theorem upper_far {y : Point 2} (hy : 0 < y 0) : 7 / 4 < radius (y - cubeCenter) := by
  rw [radius, Real.lt_sqrt (by norm_num), Fin.sum_univ_three]
  have e₀ : (y - cubeCenter) 0 = y 0 + 2 := by simp [cubeCenter]
  rw [e₀]
  nlinarith [sq_nonneg ((y - cubeCenter) 1), sq_nonneg ((y - cubeCenter) 2)]

/-- The zoomed windows as a test above the plane, with its magnetic bound. -/
theorem crossed_reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hf : Above f) (hg : Above g)
    (hd : Disjoint (tsupport ⇑f) (tsupport ⇑g)) (hε : 0 ≤ ε)
    (he : ∀ y : Config 2 2, y 0 ∈ tsupport ⇑f → y 1 ∈ tsupport ⇑g →
      visible K Δ cubeCenter cubeRadius.val (ρ.val⁻¹ • y) ≤ ε) :
    Reads μ (crossed (probe ρ f) (probe ρ g))
      (ε * (((ρ.val ^ 3)⁻¹ * ∫ y, |f y|) * ((ρ.val ^ 3)⁻¹ * ∫ y, |g y|))) := by
  intro c j q hc A hA hq
  have hρ : ρ.val ≠ 0 := ne_of_gt ρ.property
  have hfar : Far cubeCenter cubeRadius (probe ρ f) (probe ρ g) := by
    refine ⟨probe_compact ρ hf.1, probe_compact ρ hg.1, Set.disjoint_left.mpr fun v h₁ h₂ =>
      Set.disjoint_left.mp hd (probe_support ρ f h₁) (probe_support ρ g h₂),
      fun y hy => upper_far ((hf.probe ρ).2 y hy), fun y hy => upper_far ((hg.probe ρ).2 y hy)⟩
  let F : (Fin j → ℝ) → ℝ := fun v => q fun i => decide (v i < (c i.val).level)
  have hF : Measurable F := by
    refine (measurable_of_finite q).comp (Measurable.of_eval fun i => measurable_to_bool ?_)
    have hs := measurableSet_lt (measurable_pi_apply (X := fun _ : Fin j => ℝ) i)
      (measurable_const (a := (c i.val).level))
    convert hs using 1
    ext v
    simp
  have hm : Measurable fun ω : Field 2 => F fun i => ω (c i.val).test :=
    (measurable_of_finite q).comp (marks_field c j)
  have hP : MemLp (fun ω : Field 2 => F fun i => ω (c i.val).test) 2 μ.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable (∑ s, |q s|) (.of_forall fun ω =>
      Finset.single_le_sum (f := fun s => |q s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  have hv := window_bound hν hS h (x := cubeCenter) (r := cubeRadius)
    (b := fun i : Fin j => (c i.val).test)
    (fun i => ⟨(hc i.val).1, fun y hy => cube_ball ((hc i.val).2 hy)⟩) hF hP hA hq hfar hε
    (fun y hy => by
      have h₁ := he (ρ.val • y) (probe_support ρ f hy.1) (probe_support ρ g hy.2)
      rwa [inv_smul_smul₀ hρ] at h₁)
  rw [probe_mass, probe_mass, mul_assoc] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
