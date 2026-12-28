module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Magnet

/-! An exterior translation induces a special conformal variation of
the one-stress correlator and fixes the magnetic center. The stress
weight contributes its dimension and the rotation of its frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

theorem correlator_special_of_primary (hp : G.IsPrimary (fun _ => Δ))
    (hs : Conservation.Smooth G) (ht : G.IsConservedTraceless) (hx : Radial.Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (j : Fin 3) :
    fderiv ℝ (correlator G Δ i l A u) x (Radial.translation n j) =
      fderiv ℝ (fun z => correlator G Δ i l A z x) u (specialField u j) +
      6 * u j * correlator G Δ i l A u x +
      correlator G Δ i l (specialFrame u j * A - A * specialFrame u j) u x := by
  have hsm : ContDiffAt ℝ ∞ (correlator G Δ i l A u) x :=
    (correlator_smooth_of_smooth (Δ := Δ) hs hx hu hr i l A).comp x (f := fun y => (u, y))
      (g := Function.uncurry (correlator G Δ i l A)) (by fun_prop)
  have hl := Chart.moving_correlator_of_smooth (Δ := Δ) hs ht hx hu hr i l A j
  have hq := ((Chart.den_deriv j u).pow 3).mul
    (Radial.through (hsm.differentiableAt (by simp)) (Radial.translation n j))
  have he := hl.unique (hq.congr_of_eventuallyEq (by
    filter_upwards [Chart.step_good hx j, Chart.den_eventually j u] with s hy hd
    exact Chart.correlator_move_of_primary hp hx hy hu hr hd i l A))
  simp only [Pi.pow_apply, Chart.den_zero, one_pow, zero_smul, add_zero,
    Nat.cast_ofNat] at he
  linarith only [he]

theorem correlator_special (hc : G.IsConformal (fun _ => Δ)) (hx : Radial.Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2)
    (A : Tensor) (j : Fin 3) :
    fderiv ℝ (correlator G Δ i l A u) x (Radial.translation n j) =
      fderiv ℝ (fun z => correlator G Δ i l A z x) u (specialField u j) +
      6 * u j * correlator G Δ i l A u x +
      correlator G Δ i l (specialFrame u j * A - A * specialFrame u j) u x :=
  correlator_special_of_primary hc.primary hc.smooth hc.stress hx hu hr i l A j

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
