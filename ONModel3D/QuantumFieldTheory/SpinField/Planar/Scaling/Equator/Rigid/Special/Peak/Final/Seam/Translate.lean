module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transport the local mismatch to an intermediate logarithmic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

theorem Fixed.mono (h : Fixed F G u L) (he : L ≤ R) : Fixed F G u R :=
  ⟨h.1,h.2.1.trans he,fun hx hy hf hg h₀ => (h.2.2 hx hy hf hg h₀).trans he⟩

theorem unscale {X : Observable} (h : IsScalarProbe ((exp v)^3 • X)) : IsScalarProbe X := by
  have hi := h.smul ((exp v)^3)⁻¹
  rw [inv_smul_smul₀ (by positivity : (exp v)^3 ≠ 0)] at hi
  exact hi

theorem Fixed.translate (h : Fixed F G (exp v*u) L) (hv : 0 ≤ v) :
    Fixed (rebase F v) (rebase G v) u ((exp v)^3*L) := by
  have he : exp (-v)*(exp v*u) = u := by rw [exp_neg,inv_mul_cancel_left₀ (exp_pos _).ne']
  have ht : u*exp (rebase F v).t = exp v*u*exp F.t := by
    simp only [rebase,exp_add]; ring
  have hi : Count.inner (exp (rebase F v).t) u = Count.inner (exp F.t) (exp v*u) := by
    unfold Count.inner
    congr 1
    linarith only [ht]
  have hx : (rebase F v).A - (rebase G v).A = (exp v)^3 • (F.A-G.A) :=
    (smul_sub ..).symm
  rw [Fixed,hx,hi,ht]
  refine ⟨fun _ _ hh => congrArg ((exp v)^3 * ·) (h.1 hh),?_,?_⟩
  · rw [prediction_smul,abs_of_pos (by positivity : 0 < (exp v)^3)]
    exact mul_le_mul_of_nonneg_left h.2.1 (by positivity)
  intro hp hq hf hg hu
  have hf' := flux F v (exp v*u)
  have hg' := flux G v (exp v*u)
  have hc := count F v (exp v*u)
  have hd := count G v (exp v*u)
  rw [he] at hf' hg' hc hd
  rw [hf'] at hp
  rw [hg'] at hq
  rw [hc,hd]
  exact (h.2.2 hp hq (unscale (v := v) hf) (unscale (v := v) hg) hu).trans
    (le_mul_of_one_le_left ((prediction_nonneg ..).trans h.2.1)
      (one_le_pow₀ (one_le_exp hv)))

theorem Paired.translate {C : ℝ} (h : Paired F G d C) (hv : 0 ≤ v)
    (hu : exp v*u ∈ Ioc (0:ℝ) 1) (hh : |log (exp v*u)| ≤ d/64) :
    (rebase F v).t = (rebase G v).t ∧ (rebase F v).ν = (rebase G v).ν ∧
    Fixed (rebase F v) (rebase G v) u ((exp v)^3*(C*exp (-d))) :=
  ⟨congrArg (· + v) h.1,h.2.1,(h.2.2 _ hu hh).translate hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
