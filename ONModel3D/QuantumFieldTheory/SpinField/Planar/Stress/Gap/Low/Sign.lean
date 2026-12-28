module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize

/-!
# Reading the exterior conditional mean with a continuous sign

The magnetic report approximates a bounded wall in mean square.
A continuous sign of that report tests the first absolute moment,
with an error linear in the root mean square error.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open Report
open Construction.Displacement.Report (Window wall SingleBox)
open scoped Topology

variable {s : ℕ} {u d p a : ℝ} {V : PointSource n}
    {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

def sign (d x : ℝ) : ℝ := x / max d |x|

theorem continuous_sign (hd : 0 < d) : Continuous (sign d) :=
  continuous_id.div (continuous_const.max continuous_abs) fun _ =>
    (hd.trans_le (le_max_left _ _)).ne'

theorem sign_le (hd : 0 < d) (x : ℝ) : |sign d x| ≤ 1 := by
  have h : 0 < max d |x| := hd.trans_le (le_max_left _ _)
  rw [sign, abs_div, abs_of_pos h]
  exact (div_le_one h).mpr (le_max_right _ _)

theorem sign_lower (hd : 0 < d) (x y : ℝ) :
    |x| ≤ x * sign d y + d + 2 * |x - y| := by
  have h : |y| ≤ y * sign d y + d := by
    rw [sign, ← mul_div_assoc, ← sq, ← sq_abs]
    rcases le_total |y| d with hy | hy
    · rw [max_eq_left hy]
      exact hy.trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_right hy, sq, mul_div_cancel_right₀ _ (hd.trans_le hy).ne']
      exact le_add_of_nonneg_right hd.le
  have h₁ := (neg_le_abs ((x - y) * sign d y)).trans_eq (abs_mul _ _)
  have h₂ := h₁.trans (mul_le_of_le_one_right (abs_nonneg _) (sign_le hd y))
  linarith only [h, h₂, abs_sub_abs_le_abs_sub x y]

variable {F : Observable}

theorem vacuum_report (hν : IsFreeBoundaryState betaChi ν) (hd : 0 < d)
    (hN : noise.toMeasure ≪ volume) (hr : 0 < r)
    (hF : IsBoundedObservable F) (hf : DependsOn F (box r : Set Site))
    (U : Window ν C m r) (hw : Test w 1)
    (he : (∫ σ, |wall (2*r) F σ - U.value noise w σ| ^ 2 ∂ν.toMeasure) ≤ d ^ 2) :
    vacuum ν F (2*r) ≤ pairing ν F (sign d ∘ U.value noise w) + 3 * d := by
  let P := wall (2*r) F
  let Y := U.value noise w
  have hP : Continuous P :=
    Shell.continuous_gibbsAverage hF (dependsOn_box_mono (by omega) hf)
  have hY := continuous_value U hN hw
  have hZ := IsBoundedObservable.of_continuous ((continuous_sign hd).comp hY)
  have hi := IsBoundedObservable.of_continuous hP
  have hJ := IsBoundedObservable.of_continuous (hP.sub hY).abs
  have hz : DependsOn (sign d ∘ Y) {x | x ∉ box (2*r-1)} :=
    fun _ _ h => congrArg (sign d) (value_support U noise w h)
  have hl : (∫ σ, |P σ - Y σ| ∂ν.toMeasure) ≤ d := by
    simp only [sq_abs] at he
    exact le_of_sq_le_sq ((integral_abs_sq_le ν (hP.sub hY)).trans he) hd.le
  rw [pairing_wall hν hF hZ hz]
  calc
    _ ≤ ∫ σ, P σ * sign d (Y σ) + d + 2 * |P σ - Y σ| ∂ν.toMeasure := by
      exact integral_mono (hi.integrable ν).abs ((((hi.mul hZ).integrable ν).add
        (integrable_const d)).add ((hJ.integrable ν).const_mul 2)) fun σ => sign_lower hd _ _
    _ ≤ _ := by
      have hI : Integrable (fun σ => P σ * sign d (Y σ)) ν.toMeasure :=
        (hi.mul hZ).integrable ν
      have hK : Integrable (fun σ => |P σ - Y σ|) ν.toMeasure := hJ.integrable ν
      have hS : Integrable (fun σ => P σ * sign d (Y σ) + d) ν.toMeasure :=
        hI.add (integrable_const d)
      change _ ≤ (∫ σ, P σ * sign d (Y σ) ∂ν.toMeasure) + 3 * d
      rw [integral_add hS (hK.const_mul 2),
        integral_add hI (integrable_const d), integral_const, probReal_univ, one_smul,
        integral_const_mul]
      linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
