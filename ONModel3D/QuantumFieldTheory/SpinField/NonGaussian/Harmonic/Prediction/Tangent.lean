module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Curve

/-! Transfer curvature from the normal and a diagonal to a tangent. This uses the separated price at one quarter of the displacement. -/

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

theorem Cap.tangent (hc : Cap μ X d M) (h : Family μ r X)
    (hr : 2*r ≤ d) (hn : 0 ≤ M) (hF : X 0 F) (hij : i ≠ j)
    (ht : t ≤ d) (hD : 4*d ≤ D) :
    (axis i).reflectedCov μ D (incr (t • (axis j).v) F) ≤
      (t:ℝ)^2 * (2/(d:ℝ)^2 * M) := by
  let w := axis i
  let m := diag i j hij 1 (Or.inl rfl)
  have h₀ : w.mirror D 0 = (D:ℤ) • w.v := by
    rw [Normal.mirror,map_zero,sub_zero,zero_add]
  have h₁ : 2*((d:ℤ)+d) ≤ w.ht (w.mirror D 0) - w.ht 0 := by
    rw [map_zero, h₀, w.ht_zsmul_v]
    omega
  have h₂ : 2*((d:ℤ)+d) ≤ m.ht (w.mirror D 0) - m.ht 0 := by
    have he : m.ht w.v = 1 := by simp [m,w,hij.symm]
    rw [map_zero,h₀,map_zsmul,he,zsmul_eq_mul,mul_one,Int.cast_id]
    omega
  have hv : w.ht (t • (axis j).v) = 0 := by simp [w,hij]
  have he := ((h.localize hF).slab w hr).tangent_le_curves h.reflection D t (by omega) hv
  have hu : t • w.v + t • (axis j).v = t • m.v := by
    simp only [w,m,Normal.diag_v_axis,one_smul,smul_add]
  rw [hu] at he
  have hG := h.mirror hF (.coordinate i) D
  have ha := hc.curve h hr hn hF hG (.coordinate i) ht h₁
  have hb := hc.curve h hr hn hF hG (.diagonal i j hij) ht h₂
  refine he.trans ((sub_le_sub (abs_le.mp ha).2 (abs_le.mp hb).1).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
