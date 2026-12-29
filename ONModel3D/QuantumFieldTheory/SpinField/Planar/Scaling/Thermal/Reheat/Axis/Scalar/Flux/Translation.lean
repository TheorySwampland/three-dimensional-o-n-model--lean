module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Annulus

/-! Conservation makes the work of translating one insertion depend
only on the velocity near the two insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical QFTInfra.Foundation Filter MeasureTheory
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Fixed.Gap.Visitor.Global (scaled scaled_smooth scaled_compact window_center window_zero)
open scoped Topology

theorem PairLaw.shift_work {F : Entries} {r s : ℝ} (L : PairLaw F r) (hr : 0 < r)
    (hz : ∀ t > (0 : ℝ), ∀ p : Probe, divergence F t p = 0) (hs : 0 < s) (hsep : 2*s < r)
    (v : Fin 3 → Point 2 → ℝ) (hv : ∀ j, ContDiff ℝ 1 (v j))
    (hvc : ∀ j, HasCompactSupport (v j))
    (h₀ : ∀ j, v j =ᶠ[𝓝 0] fun _ => 0)
    (hp : ∀ j, v j =ᶠ[𝓝 (axisPoint r)] fun _ => axisPoint r j) :
    shiftWork F r s = ∫ x, ∑ i, ∑ j, pairTensor F r i j x * fderiv ℝ (v j) x (Rotation.axis i) := by
  let p := axisPoint r
  let T := pairTensor F r
  let u (j : Fin 3) (x : Point 2) := p j * scaled p s x
  let V (j i : Fin 3) := T i j
  have hcut : ContDiff ℝ 1 (scaled p s) := (scaled_smooth p s).of_le (by simp)
  have hcut₀ : scaled p s =ᶠ[𝓝 0] fun _ => 0 :=
    window_zero hs (by rw [zero_sub, Stress.Geometry.radius_neg, radius_axis hr]; exact hsep)
  have hcutp : scaled p s =ᶠ[𝓝 p] fun _ => 1 := window_center _ hs
  have hu (j : Fin 3) : ContDiff ℝ 1 (u j) := contDiff_const.mul hcut
  have huc (j : Fin 3) : HasCompactSupport (u j) := (scaled_compact p hs).mul_left
  have hu₀ (j : Fin 3) : u j =ᶠ[𝓝 0] fun _ => 0 :=
    hcut₀.mono fun x hx => by
      change scaled p s x = 0 at hx
      simp [u, hx]
  have hup (j : Fin 3) : u j =ᶠ[𝓝 p] fun _ => p j :=
    hcutp.mono fun x hx => by
      change scaled p s x = 1 at hx
      simp [u, hx]
  have hV (j : Fin 3) (x : Point 2) (hx : x ≠ 0) (hy : x ≠ p) (i : Fin 3) :
      ContDiffAt ℝ 1 (V j i) x := L.regular x hx hy i j
  have hdiv (j : Fin 3) :
      ∀ᵐ x : Point 2, x ≠ 0 → x ≠ p → (∑ i, fderiv ℝ (V j i) x (Rotation.axis i)) = 0 :=
    (L.conserved hr hz).mono fun x hx _ _ => congrFun hx j
  have hwork (j : Fin 3) : work (V j) (v j) = work (V j) (u j) := by
    have he := work_balance (V j) (v j) (u j) (fun _ => 0) 0 p
      (hv j) (hu j) contDiff_const (hvc j) (huc j) HasCompactSupport.zero
      (hV j) (hdiv j) ⟨0, hu₀ j⟩ ⟨p j, hup j⟩ ⟨0, EventuallyEq.rfl⟩ ⟨0, EventuallyEq.rfl⟩
      (by filter_upwards [h₀ j, hu₀ j] with x ha hb; simp [ha, hb])
      (by filter_upwards [hp j, hup j] with x ha hb; simp [ha, hb, p])
    simpa [work, current] using he
  have hi (j : Fin 3) (f : Point 2 → ℝ) (h : ContDiff ℝ 1 f) (hf : HasCompactSupport f)
      (hf₀ : f =ᶠ[𝓝 0] fun _ => 0) (hfp : f =ᶠ[𝓝 p] fun _ => p j) :
      Integrable (current (V j) f) :=
    current_integrable_of_const (V j) f 0 p h hf
      (fun x hx hy i => (hV j x hx hy i).continuousAt) ⟨0, hf₀⟩ ⟨p j, hfp⟩
  calc
    shiftWork F r s = ∫ x, ∑ j, current (V j) (u j) x := by
      unfold shiftWork work
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [current, u, V, fderiv_const_mul (hcut.differentiable one_ne_zero x),
        smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        simp only [T, p, mul_assoc, mul_left_comm (axisPoint r j)]
    _ = ∑ j, work (V j) (u j) := integral_finsetSum _ fun j _ =>
      hi j (u j) (hu j) (huc j) (hu₀ j) (hup j)
    _ = ∑ j, work (V j) (v j) := Finset.sum_congr rfl fun j _ => (hwork j).symm
    _ = ∫ x, ∑ j, current (V j) (v j) x :=
      (integral_finsetSum _ fun j _ => hi j (v j) (hv j) (hvc j) (h₀ j) (hp j)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
      simp only [current, V, T]
      rw [Finset.sum_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
