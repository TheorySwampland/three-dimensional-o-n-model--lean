module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Similarity

/-!
# First derivatives at the magnetic center

The joint smoothness of the scalar pairing makes its center derivative
a smooth function of the spectator variables. Differentiating the
finite similarity law at zero transports its direction explicitly.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff
open Matrix

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

theorem correlator_left (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    DifferentiableAt ℝ (fun v => correlator G Δ i l A v x) u := by
  have hf : ContDiffAt ℝ ∞ (fun v => (v, x)) u := contDiffAt_id.prodMk contDiffAt_const
  exact ((correlator_smooth hg hx hu hr i l A).comp (f := fun v => (v, x)) u hf).differentiableAt
    (by simp)

theorem correlator_right (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ≠ 0) (hr : radius u < 1) (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    DifferentiableAt ℝ (correlator G Δ i l A u) x := by
  have hf : ContDiffAt ℝ ∞ (fun z => (u, z)) x := contDiffAt_const.prodMk contDiffAt_id
  exact ((correlator_smooth hg hx hu hr i l A).comp (f := fun z => (u, z)) x hf).differentiableAt
    (by simp)

theorem magnet_center (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (v : Point 2) :
    HasDerivAt (fun r : ℝ => magnet G Δ i l (r • v) x)
      (fderiv ℝ (fun u => magnet G Δ i l u x) 0 v) 0 := by
  have hf : ContDiffAt ℝ ∞ (fun u => (u, x)) (0 : Point 2) :=
    contDiffAt_id.prodMk contDiffAt_const
  have hd : DifferentiableAt ℝ (fun u => magnet G Δ i l u x) 0 :=
    ((magnet_smooth hg hx i l).comp (f := fun u => (u, x)) 0 hf).differentiableAt (by simp)
  simpa only [zero_add] using through hd v

theorem magnet_derivative_smooth (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (i : Fin 2) (l : Fin n → Fin 2) (v : Point 2) :
    ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun u => magnet G Δ i l u z) 0 v) x := by
  let F := Function.uncurry (magnet G Δ i l)
  have hf : ContDiffAt ℝ ∞ (fun z => ((0 : Point 2), z)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  have hF : ContDiffAt ℝ ∞ F (0, x) := magnet_smooth hg hx i l
  have hs := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := (v, (0 : Config 2 n))))).comp (f := fun z => (0, z)) x hf
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hx.eventually] with z hz
  have hd : DifferentiableAt ℝ F (0, z) :=
    (magnet_smooth hg hz i l).differentiableAt (by simp)
  have hline := through hd (v, 0)
  simp only [Prod.mk_add_mk, Prod.smul_mk, zero_add, smul_zero, add_zero] at hline
  exact (magnet_center hg hz i l v).unique hline

namespace Motion

theorem magnet_derivative_frame {Q : Tensor} {t : ℝ}
    (hg : G.IsConformal (fun _ => Δ)) (hx : Good x) (hf : Good (frame t Q x))
    (ht : 0 < t) (hQ : Q.transpose * Q = 1) (i : Fin 2) (l : Fin n → Fin 2)
    (v : Point 2) :
    fderiv ℝ (fun u => magnet G Δ i l u (frame t Q x)) 0 v =
      t ^ (Δ - n * Δ) *
        fderiv ℝ (fun u => magnet G Δ i l u x) 0 (t • Q.transpose.mulVec v) := by
  refine (magnet_center hg hf i l v).unique
    (((magnet_center hg hx i l (t • Q.transpose.mulVec v)).const_mul
      (t ^ (Δ - n * Δ))).congr_of_eventuallyEq ?_)
  have hs : Continuous (fun r : ℝ => t * radius (r • v)) :=
    continuous_const.mul (continuous_radius.comp (continuous_id.smul continuous_const))
  filter_upwards [(hs.tendsto 0).eventually_lt_const (show t * radius ((0 : ℝ) • v) < 1 by simp [radius])] with r hr
  rw [magnet_frame hg hx ht hQ hr, mulVec_smul, smul_comm]
end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
