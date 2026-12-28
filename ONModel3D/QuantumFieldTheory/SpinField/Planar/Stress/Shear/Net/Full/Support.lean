module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Tail

/-! The smoothing of the two probe windows used by the root expansion
preserves their support margins, and their absolute masses remain
bounded independently of the smoothing length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Full

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open Response (mesh velocity)
open Response.Root (Weight)
open Response.Flux
open Law.Limit (spacing window)
open Law.Sensor (table intensity measurement)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {N : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c : ℝ} {m : ℕ → ℕ}
    {W : Grid.Window} {H : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {B C M A h L : ℝ} {u : Response.Test} {a : Spacing} {n d : ℕ}

open Passage (pitch pitch_tendsto pitch_small level level_bounds cutoff)
open Response.Smoothing (test test_compact convolve_support convolution_error)
open Response.Local (Region)
open Metric

variable {D : ℝ} {f : RealTest}

theorem test_support (hf : HasCompactSupport ⇑f) (hh : 7 * |h| ≤ D) :
    tsupport ⇑(test f hf h) ⊆ cthickening D (tsupport ⇑f) :=
  (convolve_support f h).trans (cthickening_mono hh _)

theorem test_mass (hf : HasCompactSupport ⇑f) (D : ℝ) :
    ∃ C : ℝ, ∀ h : ℝ, 7 * |h| ≤ D → |h| ≤ 1 → (∫ x, |test f hf h x|) ≤ C := by
  let E := cthickening D (tsupport ⇑f)
  have hE : IsCompact E := hf.isCompact.cthickening
  obtain ⟨L,hL⟩ := hf.exists_bound_of_continuous f.continuous
  let B := SchwartzMap.seminorm ℝ 0 7 f
  have hB : 0 ≤ B := apply_nonneg _ _
  refine ⟨(B + L) * volume.real E, fun h hh hh' => ?_⟩
  have he (x) (hx : x ∉ E) : |test f hf h x| = 0 :=
    by rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (test_support hf hh hy)), abs_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hE.measure_lt_top
  intro x _
  rw [Real.norm_eq_abs, abs_abs]
  have ht : |test f hf h x - f x| ≤ B :=
    (convolution_error f h x).trans
      (mul_le_of_le_one_right hB (pow_le_one₀ (abs_nonneg h) hh'))
  rw [← Real.norm_eq_abs] at ht ⊢
  exact (norm_le_norm_sub_add _ (f x)).trans (add_le_add ht (hL x))

def smoothed (R : Region u) (h : ℝ) (hh : 7 * |h| ≤ R.margin.radius) : Response.Test where
  left := test u.left u.compact_left h
  right := test u.right u.compact_right h
  stream := u.stream
  speed := u.speed
  compact_left := test_compact u.compact_left _
  compact_right := test_compact u.compact_right _
  compact_stream := u.compact_stream
  apart := R.margin.apart.mono (test_support u.compact_left hh) (test_support u.compact_right hh)
  inner x hx := R.margin.inner x (test_support u.compact_left hh hx)
  outer x hx := R.margin.outer x (test_support u.compact_right hh hx)

theorem fits (R : Region u) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 7 * |h| ≤ R.margin.radius := by
  have ht := Response.Coarse.tendsto_spacing.abs.const_mul 7
  rw [abs_zero, mul_zero] at ht
  exact ht.eventually_le_const R.margin.pos

def program (hA : 0 ≤ A) (R : Region u) : Schedule where
  region := R.carrier
  left := R.margin.left
  right := R.margin.right
  compact := R.apart.compact
  compact_left := R.margin.compact_left
  compact_right := R.margin.compact_right
  apart_left := R.apart.left
  apart_right := R.apart.right
  apart := R.margin.apart
  a := pitch
  depth := level hA
  f := fun t => test u.left u.compact_left (pitch t).val
  g := fun t => test u.right u.compact_right (pitch t).val
  small := pitch_small hA
  windows := by
    obtain ⟨C,hC⟩ := test_mass u.compact_left R.margin.radius
    obtain ⟨L,hL⟩ := test_mass u.compact_right R.margin.radius
    refine ⟨max C L,?_⟩
    filter_upwards [pitch_tendsto.eventually (fits R)] with t ht
    have hp : 0 < (pitch t).val := (pitch t).property
    have hh : |(pitch t).val| ≤ 1 := (abs_of_pos hp).trans_le (Passage.pitch_le t)
    exact ⟨test_support _ ht, test_support _ ht,
      (hC _ ht hh).trans (le_max_left _ _), (hL _ ht hh).trans (le_max_right _ _)⟩

theorem program_end (hA : 0 ≤ A) (R : Region u) :
    (program hA R).EndScale (cutoff A) := Eventually.of_forall (level_bounds hA)

end Full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
