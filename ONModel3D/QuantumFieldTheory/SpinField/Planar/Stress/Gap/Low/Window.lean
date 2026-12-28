module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Shift
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-!
# Embedding a scalar exterior window in the magnetic signal table

Each scalar weight lives in one color. Zero extension is valid at
both edges of the larger annulus and preserves the coefficient bound.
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

theorem continuous_value (U : Window ν C m r) (hn : noise.toMeasure ≪ volume)
    (hw : Test w 1) : Continuous (U.value noise w) :=
  (continuous_smooth hn hw).comp (continuous_pi fun _ => Signal.continuous_field _ _ _)

theorem value_support (U : Window ν C m r) (noise : ProbabilityMeasure ℝ)
    (w : (Fin m → ℝ) → ℝ) :
    DependsOn (U.value noise w) {x | x ∉ box (2*r-1)} := by
  intro σ τ h
  refine congrArg (smooth noise w) (funext fun i => Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : x ∈ box (2*r-1)
  · rw [U.support i x (fun hy => (Finset.mem_sdiff.mp hy).2 hx)]
    simp only [zero_mul]
  · rw [h x hx]

theorem window_lift (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s)
    (hr : s < r) (hr' : r ≤ 2 * s) (hC : 0 ≤ C) (U : Window ν C m r) :
    ∃ b : Fin m → Site → SpinSpace 2, (∀ i x, ‖b i x‖ ≤ C / unit ν s) ∧
      U.signal = signal 3 s b := by
  let b : Fin m → Site → SpinSpace 2 := fun i x => EuclideanSpace.single (U.color i) (U.weight i x)
  refine ⟨b, ?_, ?_⟩
  · intro i x
    change ‖PiLp.single (β := fun _ : Fin 2 => ℝ) (2 : ENNReal) (U.color i) (U.weight i x)‖ ≤ _
    rw [PiLp.norm_single, Real.norm_eq_abs]
    refine (U.bound i x).trans (div_le_div_of_nonneg_left hC (unit_pos hν hs) ?_)
    exact Real.sqrt_le_sqrt (mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 3)
      (Threshold.boxSum_mono hν (by omega)) (Threshold.boxSum_pos hν _).le (by positivity))
  · funext σ i
    let E := box (3 * r) \ box (2 * r - 1)
    have hE : E ⊆ window 3 s :=
      Finset.sdiff_subset_sdiff (Cut.box_subset (by omega)) (Cut.box_subset (by omega))
    have hi (x : Site) : ⟪b i x, (σ x).val⟫_ℝ = U.weight i x * (σ x).val (U.color i) :=
      EuclideanSpace.inner_single_left (U.color i) (U.weight i x) (σ x).val
    simp only [Window.signal, Signal.field, signal, hi]
    have hz (x : Site) (hx : x ∉ E) :
        U.weight i x * (σ x).val (U.color i) = 0 := by rw [U.support i x hx, zero_mul]
    exact (Finset.sum_subset (show E ⊆ box (3 * r) from Finset.sdiff_subset)
      (fun x _ hx => hz x hx)).symm.trans (Finset.sum_subset hE fun x _ hx => hz x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Low
end
