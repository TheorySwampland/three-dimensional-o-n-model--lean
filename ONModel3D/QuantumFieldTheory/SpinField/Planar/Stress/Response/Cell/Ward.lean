module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! The Ward test for a field constant on each centered lattice cell.
Its two magnetic factors, the variation of the first, and the stress
response are defined directly on spin configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {p : Part} {Y : ℕ → Observable} {u : Test}

variable {Q : Microscopic}

/-- One magnetic coordinate extended constantly on each cell. -/
def signal (z : Spacing → Spacing) (b : Spacing) (f : RealTest) : Observable :=
  fun σ => ∑' y : Site, b.val ^ 3 * (average f b.val (position b y) *
    ((z b).val * (σ y).val 0))

theorem signal_raw (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (σ : SpinConfiguration 2) :
    signal z b f σ = (z b).val * S b σ (componentTest 0 (probe f hf b.val)) := by
  have ht : HasSum (fun y : Site => b.val ^ 3 * (average f b.val (position b y) *
      ((z b).val * (σ y).val 0)))
      (((z b).val • S b σ) (componentTest 0 (probe f hf b.val))) := by
    apply (((lattice_scaled hS z) b).2 σ (componentTest 0 (probe f hf b.val))).congr_fun
    intro y
    unfold position
    rw [inner_componentTest (N := 2) 0 (probe f hf b.val)
      (fun j => b.val * (y j : ℝ)) (σ y).val, probe_apply]
    ring
  exact ht.tsum_eq

def product (z : Spacing → Spacing) (b : Spacing) (u : Test) : Observable :=
  fun σ => signal z b u.left σ * signal z b u.right σ

/-- Integrated rigid variation. Only the left probe moves. -/
def translation (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (u : Test) : ℝ :=
  -u.speed * ∫ σ, signal z b (axisDerivative 0 u.left) σ * signal z b u.right σ ∂ν.toMeasure

/-- The strain is evaluated at the center of the root cell. -/
def response (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) (n : ℕ) (u : Test) : ℝ :=
  let b := mesh n
  ∑' x : Site, b.val ^ 3 * ∫ σ, contraction (strain (velocity u.stream) (position b x))
    (Q n (QFTInfra.Lattice.MaximalCorrelation.translate x σ)) * product z b u σ ∂ν.toMeasure

/-- The unprojected Ward test with the original, unsmoothed cell values. -/
def WardLimit (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Microscopic) : Prop :=
  ∀ u, Tendsto (fun n => response ν z Q n u - translation ν z (mesh n) u) atTop (𝓝 0)

theorem WardLimit.of_bound {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (he : ∀ u, ∃ C ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      |response ν z Q n u - translation ν z (mesh n) u| ≤ C * h n ^ ε) :
    WardLimit ν z Q := by
  intro u
  obtain ⟨C, ε, hε, hu⟩ := he u
  have ht := (hh.rpow_const (Or.inr hε.le)).const_mul C
  rw [Real.zero_rpow hε.ne', mul_zero] at ht
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hu) ht

namespace Buffer

variable (d : Buffer u)

theorem product_eq (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hb : d.scale b.val = b.val) (σ : SpinConfiguration 2) :
    product z b u σ = magnetic S z b (d.sample b.val) σ := by
  simp only [product, signal_raw hS z b _ u.compact_left, signal_raw hS z b _ u.compact_right,
    magnetic, Fin.prod_univ_two, Test.magnetic, Matrix.cons_val_zero, Matrix.cons_val_one,
    sample, hb]

theorem translation_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (z : Spacing → Spacing) (n : ℕ) (hn : d.scale (mesh n).val = (mesh n).val) :
    translation ν z (mesh n) u = variation ν S z n (d.family n) := by
  have he (b : Spacing) :
      probe (axisDerivative 0 u.left) (compact_axisDerivative 0 u.compact_left) b.val =
        axisDerivative 0 (probe u.left u.compact_left b.val) :=
    SchwartzMap.ext (fun x => (probe_derivative 0 _ _ _ x).symm)
  simp only [translation, variation, family, sample, hn,
    signal_raw hS z _ _ (compact_axisDerivative 0 u.compact_left),
    signal_raw hS z _ _ u.compact_right, he]

theorem response_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (hS : IsRawField S)
    (z : Spacing → Spacing) (Q : Microscopic) (n : ℕ)
    (hn : d.scale (mesh n).val = (mesh n).val) :
    response ν z Q n u = physical ν S z Q n (d.family n) := by
  simp only [response, d.product_eq hS z (mesh n) hn]
  rfl

theorem tendsto_latticeReading (hw : WardLimit ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ)
    (ht : IsConformalStressTensor μ K Δ B G T)
    (hsep : Separated ν Δ B z D (correlations G) mesh)
    (hc : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0)
    (hX : ∀ p, ∀ᶠ n in atTop, IntegrableProbe p (projection Q p n)) :
    Tendsto (fun n => latticeReading ν z (projection Q) n (d.family n)) atTop
      (𝓝 (wardResponse μ Δ (velocity u.stream) u.magnetic)) := by
  have he := (hw u).add (d.tendsto_variation hS hl ht hsep)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [hc, hX .diagonal, hX .shear, d.eventual_scale] with n hn hd hf hb
  have hJ (p : Part) : Integrable (projection Q p n) ν.toMeasure := by
    cases p
    · exact hd.integrable_state hν
    · exact hf.integrable_state hν
  rw [d.response_eq ν hS z Q n hb, d.translation_eq ν hS z n hb,
    latticeReading_eq hν hS hn.1 hn.2 hJ, sub_add_cancel]

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
