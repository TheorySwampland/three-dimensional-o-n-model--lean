module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Clip.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! Use one conditional draw for all windows. The projection of a
Lipschitz test differs from the test of the means by a uniformly
vanishing sum of standard deviations, even for overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

open scoped NNReal

variable {C : ℝ≥0} {g : (ι → ℝ) → ℝ}

private theorem mean_error {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hg : LipschitzWith C g)
    {F : ι → Ω → ℝ} (hF : ∀ i, MemLp (F i) 2 μ) (x : ι → ℝ) (r : ι → ℝ)
    (h : ∀ i, (∫ σ, (F i σ - x i)^2 ∂μ) ≤ r i) :
    ‖(∫ σ, g (fun i => F i σ) ∂μ) - g x‖ ≤ (C:ℝ) * ∑ i, √(r i) := by
  let d (i : ι) (σ : Ω) := ‖F i σ - x i‖
  have hm (i) : MemLp (d i) 2 μ := ((hF i).sub (memLp_const (x i))).norm
  have hd (i) : Integrable (d i) μ := (hm i).integrable (by norm_num)
  have h₁ (i) : (∫ σ, d i σ ∂μ) ≤ √(r i) := by
    apply Real.le_sqrt_of_sq_le
    refine (StatisticalMechanics.Stiffness.Stem.sq_integral_le (hm i)).trans ?_
    simpa only [d,Real.norm_eq_abs,sq_abs] using h i
  have hi := (lip_mem hg hF).integrable (by norm_num)
  have hj : Integrable (fun σ => (C:ℝ) * ∑ i, d i σ) μ :=
    (integrable_finsetSum _ fun i _ => hd i).const_mul _
  have hg' : (∫ _ : Ω, g x ∂μ) = g x := by simp
  rw [← hg',← integral_sub hi (integrable_const _)]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (hi.sub (integrable_const _)).norm hj ?_).trans ?_)
  · intro σ
    refine (hg.norm_sub_le (fun i => F i σ) x).trans
      (mul_le_mul_of_nonneg_left ?_ C.property)
    exact (pi_norm_le_iff_of_nonneg
      (show 0 ≤ ∑ i, d i σ from Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
      fun i => Finset.single_le_sum (f := fun j => d j σ) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
  rw [integral_const_mul,integral_finsetSum _ fun i _ => hd i]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h₁ i) C.property

namespace Signal

variable (s : Signal v l f)

def sample (N : ℕ) (σ : Site → A) (i : ι) :=
  ∑ j : ↥(box N), letter (s.stride • j.val) (s.test i N j.val) σ

def expected (N : ℕ) (g : (ι → ℝ) → ℝ) (ω : Field 2) :=
  ∫ σ, g (s.sample N σ) ∂v.W.sensor.given ω

omit [Fintype ι] in
theorem sample_mem (N : ℕ) (ω : Field 2) (i : ι) :
    MemLp (fun σ => s.sample N σ i) 2 (v.W.sensor.given ω) := by
  refine memLp_finsetSum Finset.univ (f := fun j : ↥(box N) =>
    letter (s.stride • j.val) (s.test i N j.val)) (fun j _ => ?_)
  exact MemLp.of_bound (letter_measurable _ _).aestronglyMeasurable _
    (Eventually.of_forall (letter_norm _ _))

theorem draw_limit (hg : LipschitzWith C g) :
    ∃ e : ℕ → ℝ, (∀ N, 0 ≤ e N) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ N, ∀ᵐ ω ∂(normalizedLaw Q).toMeasure,
        ‖s.expected N g ω - g (fun i => s.field i N ω)‖ ≤ e N := by
  let r (N : ℕ) (i : ι) := ∑ j : ↥(box N), ‖s.test i N j.val‖ ^ 2
  refine ⟨fun N => (C:ℝ) * ∑ i, √(r N i),
    fun _ => mul_nonneg C.property (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _),?_,?_⟩
  · simpa only [Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => s.error i).const_mul (C:ℝ)
  intro N
  filter_upwards [ae_all_iff.mpr fun i => s.mean_eq i N] with ω hω
  apply mean_error hg (s.sample_mem N ω) _ (r N)
  intro i
  rw [hω i,← Finset.sum_attach (box N),Finset.attach_eq_univ]
  exact draw_square v.W (fun j : ↥(box N) => s.stride • j.val)
    (fun _ _ h => disjoint_lattice_boxes s.gap (fun he => h (Subtype.ext he)))
    (fun j => s.test i N j.val) ω

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
