module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Stencil

/-! The innermost ball may contain coincident sites. Only the two ends
of each measured bond are kept apart. Their two magnetic units are
those at the inverse width of the stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

open Critical.Interaction (Kernel)
open QFTInfra.Field.CorrelationFunction
open NonGaussian

namespace ContactGrid

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {J : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {a : ℕ → Spacing}
    {D : Calibration} {W : Part → Width} {b : Spacing}

open Insertion.Radial (Index color)
open Shell (endpoint stencilSize)

variable {R d L : ℝ} {x : Site} {Y : Fin n → Finset Site}
    {g : Fin n → Site → ℝ} {u A : Fin n → ℝ}

theorem endpoint_gap (m : ℕ+) (i : Index) (x : Site) :
    1 * (m.val : ℝ) ≤ ‖(x + -endpoint m i) - (x + endpoint m i)‖ := by
  let j := (axes i.1).1
  have hne : (axes i.1).1 ≠ (axes i.1).2 :=
    (show ∀ k : Fin 3, (axes k).1 ≠ (axes k).2 by decide) _
  have hj : endpoint m i j = m.val := by simp [endpoint, offset, j, hne]
  refine le_trans ?_ (norm_le_pi_norm _ j)
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, hj, Int.norm_eq_abs, Int.cast_sub,
    Int.cast_add, Int.cast_neg, Int.cast_natCast]
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m.val]) (neg_le_abs _)

def MarkedEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (n : ℕ) (b : Spacing) (R d L : ℝ) : Prop :=
  ∀ (m : ℕ+) (i : Index) (x : Site) (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ)
    (l : Fin n → Fin 2) (u A : Fin n → ℝ), Envelope b R x Y g u A →
    (∀ t, b.val * m.val ≤ u t) →
    |∫ σ, (z (inverseWidth m)).val ^ 2 * (σ (x + endpoint m i)).val (color i) *
      (σ (x + -endpoint m i)).val (color i) * packet z b l Y g σ ∂ν.toMeasure| ≤
        L * windowCost d u A

theorem marked_estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M J K Δ) (n : ℕ)
    (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ b : Spacing in atBot, MarkedEstimate ν z n b R d L := by
  obtain ⟨L, hL, he⟩ := small_window_marked_bound hν hS h n hd hd' hR one_pos
  refine ⟨L, hL, ?_⟩
  filter_upwards [he] with b hb m i x Y g l u A ha hu
  rw [packet_filter z b l Y g (fun i v => g i v ≠ 0) (fun _ _ _ h => h)]
  exact hb m _ _ (color i) u x (fun i => (Y i).filter (fun v => g i v ≠ 0)) g l A
    (endpoint_gap m i x) hu ha.upper ha.nonneg
    (fun i y hy => ha.size i y (Finset.mem_filter.mp hy).1)
    (fun i y hy => ha.support i y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)

theorem MarkedEstimate.template_packet (h : MarkedEstimate ν z n b R d L)
    (m : ℕ+) (T : Tensor) (l : Fin n → Fin 2) (ha : Envelope b R x Y g u A)
    (hu : ∀ i, b.val * m.val ≤ u i) :
    (m.val : ℝ) ^ 3 * |packetMoment ν (template Δ B z m T) z b l x Y g| ≤
      stencilSize Δ B T * (L * windowCost d u A) := by
  let w := Insertion.Radial.coefficient Δ B (Real.sqrt 2) T
  let F (i : Index) : Observable := fun σ =>
    (z (inverseWidth m)).val ^ 2 * (σ (x + endpoint m i)).val (color i) *
      (σ (x + -endpoint m i)).val (color i) * packet z b l Y g σ
  have hi (i : Index) : Integrable (F i) ν.toMeasure :=
    ((((coordinate_bounded _ _).smul _).mul (coordinate_bounded _ _)).mul
      (packet_bounded _ _ _ _ _)).integrable ν
  have he : (-(m.val : ℝ) ^ 3) * packetMoment ν (template Δ B z m T) z b l x Y g =
      ∑ i, w i * ∫ σ, F i σ ∂ν.toMeasure := by
    rw [packetMoment, ← integral_const_mul]
    have he' (σ : SpinConfiguration 2) :
        (-(m.val : ℝ) ^ 3) * (template Δ B z m T (QFTInfra.Lattice.MaximalCorrelation.translate x σ) * packet z b l Y g σ) =
          ∑ i, w i * F i σ := by
      rw [← mul_assoc, Shell.packet_single, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp only [he']
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
    simp only [integral_const_mul]
  have he' := congrArg abs he
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (m.val : ℝ) ^ 3)] at he'
  rw [he', stencilSize, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h m i x Y g l u A ha hu) (abs_nonneg _)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
