module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Reference
import Mathlib.Tactic.Positivity

/-! Finiteness of the complete pressure and the two
variations retained in the window, with no rate condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

theorem masked {g : Point 2 → ℝ} (hg : Continuous g) (n : ℝ) (hs : 0 < s) :
    Integrable (fun x => Elapsed.mask n s x*g x) := by
  obtain ⟨S,hS,h⟩ := Elapsed.compact n hs
  have hm : Continuous (Elapsed.mask n s) :=
    (Source.Cap.window_smooth _).continuous.comp (continuous_id.const_smul (-√s))
  refine (hm.mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hS (fun x hx => ?_))
  exact h s le_rfl x (left_ne_zero_of_mul hx)

variable (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
include hν hρ hA hw

theorem shifted (n t : ℝ) (hs : 0 < s) :
    Integrable (fun x => Elapsed.mask n s x*Seam.k F w (shiftTime t s x) s x) := by
  have hq : Continuous (fun x => Q s x) :=
    continuous_const.mul (Equator.Quiet.Sphere.smooth_radius.continuous.div_const (4:ℝ))
  have ht : Continuous (shiftTime t s) :=
    continuous_const.add ((continuous_const.add hq).log (fun x => (D_pos hs.le x).ne'))
  exact masked ((Scalar.continuous_fixed hν hρ hA hw hs.le).comp
    (ht.prodMk continuous_id)) n hs

theorem reference_integrable (n t : ℝ) (hs : 0 < s) :
    Integrable (reference F w n t s) := by
  have hk := Scalar.continuous_point hν hρ hA hw t hs.le
  have hl := left_continuous hν hρ hA hw t hs.le
  have hi := (k_integrable hν hρ hA hw t hs.le).add (masked (hl.sub hk) n hs)
  have hm : Integrable (fun x => exp (6*t)*reference F w n t s (-(exp t) • x)) :=
    hi.congr (.of_forall (fun x => (reference_eq F w n t s x).symm))
  apply (integrable_comp_smul_iff volume _ (neg_ne_zero.mpr (exp_pos t).ne')).mp
  exact (hm.const_mul (exp (6*t))⁻¹).congr (.of_forall (fun x =>
    inv_mul_cancel_left₀ (exp_pos _).ne' _))

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
