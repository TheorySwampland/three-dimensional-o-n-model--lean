module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Local data for the same physical mesh at all radii of the contact
calculation. The tensor bound is uniform on the moving interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical Filter NonGaussian Real Set
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Selection.Observation.Estimate
open Discrete (Raw vector)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing error)
open Rigid.Special.WallFilter (Reading Polar tensor_local trajectory_local)

structure Located (ν : Grid.Law) (U : Raw) (t u B : ℝ) : Prop where
  time : 0 ≤ t
  radius : u ∈ Ioc 0 1
  room : 128 ≤ u*exp t
  price : Ward.price₃ U (log (u/64)+t) ≤ B
  trace : ∀ σ, (U σ).trace = 0
  scalar : ∀ i j, IsScalarProbe (fun σ => U σ i j)
  support : ∀ i j, DependsOn (fun σ => U σ i j) (box (Count.inner (exp t) u) : Set Site)
  read : ∀ i, Reading ν (u/64 * exp t / 2) (vector (spacing t) U i)
  polar : Polar (vector (spacing t) U)

variable {ν : Grid.Law} {k : ℕ} {D α κ A ξ : ℝ}

theorem located (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 0 ≤ A) (hξ : 0 < ξ) (hξ' : ξ < 1)
    (hδ : ξ < 1/200 * (α/20) * κ)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ) :
    ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, ∀ u ∈ Ioc (0:ℝ) 1,
      error ξ t ≤ u/64 → Located ν (trajectory ν k hk D α κ A t) t u B := by
  obtain ⟨B,hb⟩ := hw 1 one_pos
  have ht : Tendsto (fun t : ℝ => exp (t/2)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hb,trajectory_local hν hk D hp hA hξ hδ,tensor_local hν hk D hp hA hξ hδ,
    Peak.Wall.trajectory_local hν hk D hp hA,Discrete.Change.late hξ' 1,
    ht.eventually_ge_atTop 2,eventually_ge_atTop (0:ℝ)] with t hb' hv hx hm hl ht₂ ht₀ u hu he
  obtain ⟨l,C,hU,_,hb₀⟩ := hm
  obtain ⟨hr,hp'⟩ := hv (u/64) he
  have he' := mul_le_mul_of_nonneg_right he (exp_pos t).le
  have hu' := hu.1
  have ht₁ : 2 ≤ error ξ t * exp t := by
    rw [error,← exp_add]
    exact ht₂.trans (exp_le_exp.mpr (by linarith only [hl]))
  have hs : |log (u/64)+t-t| ≤ 1*t^ξ := by
    rw [add_sub_cancel_right,one_mul,abs_of_nonpos
      (log_nonpos (by positivity) (by linarith only [hu.2])),neg_le]
    exact (le_log_iff_exp_le (by positivity)).mpr he
  refine ⟨ht₀,hu,by linarith only [ht₁,he'],(hb' _ hs).trans (le_max_right ..),hU.traceless,
    fun i j => ⟨hb₀ i j,⟨l,hU.support i j⟩,?_⟩,(hx _ he).support,hr,hp'⟩
  intro O σ τ e
  exact congrArg (fun T : Stress.Tensor => T i j) (hU.invariant O σ τ e)

variable {F : Frame} {U : Raw} {u B M c C P r : ℝ}

theorem Located.prepare (h : Located F.ν U F.t u B) (hν : IsFreeBoundaryState betaChi F.ν)
    (hV : F.V = vector (spacing F.t) U)
    (p : Primitive F.ν F.V (exp F.t) M c C r P F.A) (hC : 0 ≤ C) (hp : 0 ≤ P)
    (hr : r ∈ Icc 0 1) (hw : u/64 ∈ Icc (exp (-(c*M))) (exp (c*M))) :
    Count.Prepared (exp F.t) u (64^4*C*P*u^(-r)) (C*exp (-(c*M))) F.A F.defect := by
  refine Count.prepare hν p (exp_pos _) h.radius h.room hr hC hp hw ?_ ?_
  · rw [hV]
    exact h.polar
  rw [hV]
  exact h.read

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
