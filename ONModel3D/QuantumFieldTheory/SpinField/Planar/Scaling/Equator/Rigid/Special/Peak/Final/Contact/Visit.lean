module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Contact.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Assembly.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The active single-hole panel and the optical field
estimates give the contact modulus on the actual visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Contact

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Equator.Quiet.Profile (bump bump_smooth bump_compact bump_deriv_support smooth_zero smooth_deriv)
variable {c d : Point 2} {B C D A H J K R E M U V h : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {δ γ C₀ L : ℝ}
open Peak (Sample)

def Bound (o : Scene hν hS hp) (r : Rates) (γ L : ℝ) (z : Sample) :=
  let M := o.depth z.L z.R z.j
  let F := o.frame r z.L z.R z.j
  let w := o.window r z.L z.R z.j
  ∀ s ∈ Peak.Exchange.band (γ*M), ∀ t ∈ Icc (0:ℝ) 1, ∀ h ∈ Icc (0:ℝ) 1,
    Diagonal.Contact F w t s h (exp (L*(γ*M)) * h^(1/2:ℝ))

def General (o : Scene hν hS hp) :=
  ∃ L ≥ (1:ℝ), o.Uniform fun r γ => o.Late (Bound o r γ L)

theorem visit {Y Z : ℝ} {z : Sample} {model : Single.Model ν (B+1) o.initial.g.cost}
    (hm : M = o.depth z.L z.R z.j) (hy : Smooth ν Y) (hb : Optics.Constants ν Z)
    (hz : o.Valid z) (hγ : 0 < γ) (hx : Single.Active o r γ K R A model z)
    (hp' : ∀ σ ∈ Icc (exp (-(γ*M))) (exp (γ*M)),
      Single.Data (o.frame r z.L z.R z.j) (o.window r z.L z.R z.j)
        σ (1+3*γ*M) (exp (γ*M)) B (M/2) (K*exp (K*γ*M)))
    (he : cost (B+1) (exp (R*(γ*M))) (K*exp (K*(γ*M))) (exp (4*(γ*M)))
      (o.R.K+2) Y Z ≤ exp (L*(γ*M))) :
    Bound o r γ L z := by
  subst M
  obtain ⟨hd,N,h⟩ := hx
  let M := o.depth z.L z.R z.j
  intro σ hσ t ht h' hh c hc
  have ht' : t ∈ Icc (0:ℝ) (1+3*γ*M) :=
    ⟨ht.1,ht.2.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hd))⟩
  have hr : h' ≤ exp (γ*M) := hh.2.trans (one_le_exp (mul_nonneg hγ.le hd))
  have hf := hp' σ hσ
  rw [mul_assoc K γ] at hf
  have hk := continuity h (by rw [add_sub_cancel_right]; exact hf)
    ht' (Rate.size_upper hz hd) (by positivity) hy hb hr c hc
  exact hk.trans (mul_le_mul_of_nonneg_right he (rpow_nonneg hh.1 _))

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
