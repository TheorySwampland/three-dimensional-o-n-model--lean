module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Grid

/-! Expand a plane average and its reflection against the same two-dimensional grid. Normal differences therefore use exactly the kernel controlled by the transverse row sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open QFTInfra.LatticeMaximalCorrelation.Normal (axis diag)
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : QFTInfra.LatticeMaximalCorrelation.Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

def plane (l N : ℕ) (j k : Fin 3) (F : Configuration S → ℝ) :=
  avg (step l j) N (avg (step l k) N F)

omit [MeasurableSpace S] in
theorem expand (l N : ℕ) (j k : Fin 3) (F : Configuration S → ℝ) :
    plane l N j k F =
      ((N:ℝ)^2)⁻¹ • ∑ p ∈ square N, shift (grid l j k p) F := by
  unfold plane avg line square
  rw [Finset.sum_product]
  simp only [grid,shift_smul,shift_sum,shift_shift,← Finset.smul_sum,smul_smul,sq,mul_inv]

omit [IsProbabilityMeasure μ] in
theorem covariance_grid (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (hij : i ≠ j) (hik : i ≠ k) (l : ℕ) (d : ℤ) (p q : Index) :
    covariance (shift (grid l j k p) F)
      ((axis i).reflect d (shift (grid l j k q) F)) μ =
      read μ (axis i) F d (grid l j k q - grid l j k p) := by
  rw [read,Normal.reflect_shift,grid_zero l hij hik,sub_zero,
    ← cov_shift hμ (grid l j k p) hF
      (mem_shift hμ _ ((axis i).mem_reflect hμ d hF)),shift_shift,add_sub_cancel]

theorem plane_form (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (hij : i ≠ j) (hik : i ≠ k) (l N : ℕ) (d : ℤ) :
    (axis i).reflectedCov μ d (plane l N j k F) =
      ((N:ℝ)^2)⁻¹ ^ 2 * ∑ p ∈ square N, ∑ q ∈ square N,
        read μ (axis i) F d (grid l j k q - grid l j k p) := by
  have he : (axis i).reflect d (plane l N j k F) =
      ((N:ℝ)^2)⁻¹ • ∑ q ∈ square N, (axis i).reflect d (shift (grid l j k q) F) := by
    rw [expand]
    funext ω
    simp [Normal.reflect]
  have ha (p) := mem_shift hμ (grid l j k p) hF
  have hb (q) := (axis i).mem_reflect hμ d (ha q)
  rw [Normal.reflectedCov,he,expand,covariance_smul_left,covariance_smul_right,
    covariance_sum_left' (fun p _ => ha p) (memLp_finsetSum' _ fun q _ => hb q),
    ← mul_assoc,← sq]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [covariance_sum_right' (fun q _ => hb q) (ha p)]
  exact Finset.sum_congr rfl fun q _ => covariance_grid hμ hF hij hik l d p q

omit [IsProbabilityMeasure μ] in
theorem slab_plane (hμ : IsReflectionPositiveState μ) (hF : Slab μ (axis i) l F)
    (hij : i ≠ j) (hik : i ≠ k) (N : ℕ) :
    Slab μ (axis i) l (plane l N j k F) :=
  (hF.tangent hμ (step_zero _ hik) _).tangent hμ (step_zero _ hij) _

theorem Rate.plane_drop {A ε : ℝ} (hc : Rate μ X l M) (h : Family μ r X)
    (hr : 2*r ≤ l) (hl : 0 < l) (hm : 0 ≤ M) (hn : 0 ≤ C) (hnear : Cap μ X l C)
    (hs : SmallTail A ε) (hF : X 0 F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : 0 < N) :
    (axis i).reflectedCov μ l (plane l N j k F) -
      (axis i).reflectedCov μ (2*l) (plane l N j k F) ≤ (A*C + ε*M)/(N:ℝ)^2 := by
  let G := (axis i).reflect 0 F
  have hg := slab_plane h.reflection ((h.localize (h.reverse hF i)).slab _ hr) hij hik N
  have he : (axis i).reflectedCov μ (2*l) (plane l N j k G) ≤
      (axis i).reflectedCov μ l (plane l N j k G) :=
    (axis i).reflectedCov_antitone h.reflection hg le_rfl (by omega)
  refine (le_add_of_nonneg_right (sub_nonneg.mpr he)).trans ?_
  simp only [plane_form h.reflection (h.localize hF).memLp hij hik,
    plane_form h.reflection ((axis i).mem_reflect h.reflection 0 (h.localize hF).memLp) hij hik,
    G,← mul_sub,← mul_add,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := square N) (fun p _ =>
      hc.row h hr hl hm hn hnear hs hF hij hik hjk N p)) (sq_nonneg _)).trans_eq ?_
  rw [Finset.sum_const,square_size,nsmul_eq_mul,Nat.cast_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
