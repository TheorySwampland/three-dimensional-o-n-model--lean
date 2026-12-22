module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Slide

/-! Pair opposite reflections before taking a normal drop. The two first differences cancel, leaving a pair of transverse covariance curvatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open Normal (axis diag)
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

def read (μ : Measure (Configuration S)) (n : Normal) (F : Configuration S → ℝ)
    (d : ℤ) (z : Site) := covariance F (shift z (n.reflect d F)) μ

def gamma (μ : Measure (Configuration S)) (F : Configuration S → ℝ)
    (i : Fin 3) (l : ℕ) (z : Site) :=
  read μ (axis i) F l z - read μ (axis i) F (2*l) z +
    (read μ (axis i) ((axis i).reflect 0 F) l z -
      read μ (axis i) ((axis i).reflect 0 F) (2*l) z)

omit [IsProbabilityMeasure μ] in
theorem reverse_read (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ) (hz : n.ht z = 0)
    (d : ℤ) : read μ n (n.reflect 0 F) d z = read μ n F (-d) z := by
  have he := covariance_comp (n.mirror_preserving hμ 0) hF
    (mem_shift hμ z (n.mem_reflect hμ (-d) hF))
  change covariance (n.reflect 0 F) (n.reflect 0 (shift z (n.reflect (-d) F))) μ = _ at he
  rw [Normal.reflect_shift,hz,sub_zero,Normal.reflect_reflect,sub_neg_eq_add,zero_add] at he
  rw [read,Normal.reflect_reflect,sub_zero]
  exact he

theorem second (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (n : Normal) (t : ℕ) (z : Site) :
    covariance (incr (t • n.v) F) (shift z (incr (t • n.v) (n.reflect 0 F))) μ =
      2 * read μ n F 0 z - read μ n F (-(t:ℤ)) z - read μ n F t z := by
  let G := n.reflect 0 F
  let u := t • n.v
  have hG := n.mem_reflect hμ 0 hF
  have he : covariance (shift u F) (shift z G) μ =
      covariance F (shift z (shift (-u) G)) μ := by
    rw [shift_comm,← cov_shift hμ u hF (mem_shift hμ (-u) (mem_shift hμ z hG)),
      shift_shift,add_neg_cancel,shift_zero]
  have he' : covariance (shift u F) (shift z (shift u G)) μ =
      covariance F (shift z G) μ := by
    rw [shift_comm,cov_shift hμ _ hF (mem_shift hμ _ hG)]
  have hu := mem_shift hμ u hF
  have hv := mem_shift hμ z hG
  have hw := mem_shift hμ z (mem_shift hμ u hG)
  change covariance (shift u F - F) (shift z (shift u G - G)) μ = _
  rw [shift_sub,covariance_sub_left hu hF (hw.sub hv),covariance_sub_right hu hw hv,
    covariance_sub_right hF hw hv,he,he']
  have h₁ : shift (-u) G = n.reflect (-(t:ℤ)) F := by
    simp only [u,G,← natCast_zsmul,← neg_smul,Normal.shift_reflect,zero_add]
  have h₂ : shift u G = n.reflect t F := by
    simp only [u,G,← natCast_zsmul,Normal.shift_reflect,zero_add]
  rw [h₁,h₂]
  simp only [read,G]
  ring

theorem gamma_eq (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ)
    (hz : (axis i).ht z = 0) (l : ℕ) :
    gamma μ F i l z =
      covariance (incr ((2*l) • (axis i).v) F)
        (shift z (incr ((2*l) • (axis i).v) ((axis i).reflect 0 F))) μ -
      covariance (incr (l • (axis i).v) F)
        (shift z (incr (l • (axis i).v) ((axis i).reflect 0 F))) μ := by
  simp only [gamma,reverse_read hμ hF hz,second hμ hF,Nat.cast_mul,Nat.cast_two]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
