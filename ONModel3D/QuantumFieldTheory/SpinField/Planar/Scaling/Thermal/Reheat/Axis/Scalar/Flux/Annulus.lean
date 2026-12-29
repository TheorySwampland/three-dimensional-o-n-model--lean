module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Conservation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Flux.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Window

/-! Dilation flux through a large annulus equals two centered
small-annulus fluxes and the translation work at the moving leg.
The three cutoffs are constant on neighborhoods of both insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open Stress.Fixed.Gap.Visitor.Global (scaled scaled_smooth scaled_compact window_center
  window_one window_zero)
open scoped Topology

def shiftWork (F : Entries) (r s : ℝ) : ℝ :=
  work (fun i x => ∑ j, axisPoint r j * pairTensor F r i j x) (scaled (axisPoint r) s)

def centered (T : TwoTensor) (p : Point 2) (s : ℝ) : ℝ :=
  work (contracted T p) (scaled p s)

theorem radius_axis {r : ℝ} (h : 0 < r) : radius (axisPoint r) = r := by
  simp [radius,axisPoint,Fin.sum_univ_three,Real.sqrt_sq h.le]

variable {F : Entries} {r s R : ℝ}

theorem PairLaw.balance (L : PairLaw F r) (hr : 0 < r)
    (hz : ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0)
    (hs : 0 < s) (hsep : 2*s < r) (hbig : r < R) :
    centered (pairTensor F r) 0 R =
      centered (pairTensor F r) 0 s + centered (pairTensor F r) (axisPoint r) s +
        shiftWork F r s := by
  let p := axisPoint r
  let T := pairTensor F r
  have hR := hr.trans hbig
  have h0 : radius p = r := radius_axis hr
  have hR₀ : scaled 0 R =ᶠ[𝓝 0] fun _ => 1 := window_center _ hR
  have hRp : scaled 0 R =ᶠ[𝓝 p] fun _ => 1 :=
    window_one hR (by rw [sub_zero,h0]; exact hbig)
  have hu₀ : scaled 0 s =ᶠ[𝓝 0] fun _ => 1 := window_center _ hs
  have hup : scaled 0 s =ᶠ[𝓝 p] fun _ => 0 :=
    window_zero hs (by rw [sub_zero,h0]; exact hsep)
  have hv₀ : scaled p s =ᶠ[𝓝 0] fun _ => 0 :=
    window_zero hs (by rw [zero_sub,Stress.Geometry.radius_neg,h0]; exact hsep)
  have hvp : scaled p s =ᶠ[𝓝 p] fun _ => 1 := window_center _ hs
  have smooth (a : Point 2) (b : ℝ) : ContDiff ℝ 1 (scaled a b) :=
    (scaled_smooth a b).of_le (by simp)
  have hc : ∀ᵐ x : Point 2, x ≠ 0 → x ≠ p →
      (∑ i, fderiv ℝ (contracted T 0 i) x (Rotation.axis i)) = 0 := by
    filter_upwards [L.conserved hr hz] with x hx hx₀ hxp
    exact contracted_conserved (L.regular _ hx₀ hxp) hx (L.trace _ hx₀ hxp)
  have he := work_balance (contracted T 0) (scaled 0 R) (scaled 0 s) (scaled p s) 0 p
    (smooth ..) (smooth ..) (smooth ..)
    (scaled_compact _ hR) (scaled_compact _ hs) (scaled_compact _ hs)
    (fun x hx hy => contracted_smooth (L.regular x hx hy)) hc
    ⟨_,hu₀⟩ ⟨_,hup⟩ ⟨_,hv₀⟩ ⟨_,hvp⟩
    (by filter_upwards [hR₀,hu₀,hv₀] with x a b c; simp [a,b,c])
    (by filter_upwards [hRp,hup,hvp] with x a b c; simp [a,b,c])
  have hi (V : Fin 3 → Point 2 → ℝ)
      (h : ∀ x, x ≠ 0 → x ≠ p → ∀ i, ContinuousAt (V i) x) :
      Integrable (current V (scaled p s)) :=
    current_integrable_of_const V _ 0 p (smooth ..) (scaled_compact _ hs) h ⟨_,hv₀⟩ ⟨_,hvp⟩
  have hw : Integrable (current (contracted T p) (scaled p s)) :=
    hi _ fun x hx hy i => (contracted_smooth (L.regular x hx hy) i).continuousAt
  have ht : Integrable (current (fun i x => ∑ j, p j * T i j x) (scaled p s)) :=
    hi _ fun x hx hy i => by
      have hu : ContDiffAt ℝ 1 (fun z => ∑ j, p j * T i j z) x :=
        ContDiffAt.sum fun j _ => contDiffAt_const.mul (L.regular x hx hy i j)
      exact hu.continuousAt
  rw [work_split hw ht,← add_assoc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
end
