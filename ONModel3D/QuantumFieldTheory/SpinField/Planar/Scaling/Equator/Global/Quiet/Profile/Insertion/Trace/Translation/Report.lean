module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize the two-site experiment on the smoothed physical
trajectory. The free-law table is fixed before choosing the
separation and both cutoff radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Filter Critical Real NonGaussian Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw)
open Discrete.Cover (Layout Sizes horizon box_le wordRadius)
open Discrete.Change.Coarse (trajectory)
open Mesh (Parameters)
open Mesh.Root (Nets)
open Peak.Wall (terminal)
open Selection.Speed (spacing)
open Response (mesh mesh_val)
open Equator.Trace.Source.Local.Report

variable {ν : Mesh.Grid.Law} {A α κ D ξ h β P B : ℝ} {k : ℕ}

theorem offset_le {n m : ℕ} {g : ℕ → ℝ} (hs : Response.Root.Scale n A (g n))
    (hh : 128 * Response.Local.width A (g n) ≤ (mesh n).val * m) :
    Discrete.Change.radius g n ≤ m := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hs.positive
  have hg := hs.spacing
  have hw := le_mul_of_one_le_right hg.le hs.depth
  have ho := hs.small
  have h₁ : g n ^ 8 ≤ g n := by
    exact pow_le_of_le_one hg.le (by linarith only [ho,hw]) (by decide : (8:ℕ) ≠ 0)
  rw [Response.Local.width,mesh_val hs.positive,← div_eq_inv_mul,le_div_iff₀ hn] at hh
  apply Nat.floor_le_of_le
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hn.le,
    mul_le_mul_of_nonneg_left hw hn.le,mul_pos hn hg]

def Tested (hν : IsFreeBoundaryState betaChi ν) (U : ℝ → Raw) (ξ h B t : ℝ) : Prop :=
  ∀ {F : Frame}, F.t = t → ∀ {w : Site} {u L : ℝ},
    8*h < ‖F.position w‖ → ‖F.position w‖ ≤ B → 4*u ≤ h → 1 ≤ L → B ≤ L →
    ∃ (W : Discrete.Window 2) (Z : Equator.Trace.Difference.Tensor),
      Ward.Rigid (spacing F.t) W ![0,w] (box (F.extent L)) ∧
      W.v ![0,w] = Ward.curl Z ∧ LocalVelocity F W u w (24*B) ∧
      |report hν t^2 * (Tail.gradient ν (spacing t) (U t) (fun _ => 0) W ![0,w] -
        velocity ν (fun _ => 0) ![0,w])| ≤ Selection.Speed.error ξ t

theorem tested_of_pointwise (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 0 ≤ A)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (hh : 0 < h) (hu : h ≤ 1) (B : ℝ)
    (hpw : Discrete.Cover.Increment.pointwise hν (Mesh.Grid.Window.standard k hk)
      (Mesh.Grid.heights k D) k α κ A ξ 1 2) :
    ∀ᶠ t in atTop, Tested hν (trajectory ν k hk D α κ A) ξ h B t := by
  have hsmall := (Contact.tendsto_power hξ zero_lt_one).const_mul B
  rw [mul_zero] at hsmall
  filter_upwards [Discrete.Cover.eventually_sizes hξ hξ₁ zero_lt_one hh hu,
    Ward.Blur.eventually_room hξ hξ₁ zero_lt_one,
    Discrete.Cover.Interpolation.eventually_width hp hA hξ hξ₁ zero_lt_one hδ,
    Discrete.Common.Stokes.scale hp hA,eventually_ge_atTop (0:ℝ),hpw,
    Peak.Wall.trajectory_local hν hk D hp hA,
    hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 3)]
    with t hs hr hw ht ht₀ hv hlocal hx
  intro F hF w u L hw₁ hw₂ h₁ h₂ h₃
  subst t
  let a := spacing F.t
  let n := terminal F.t
  let b := mesh n
  let m := Contact.width ξ (2*1) F.t
  let r := Contact.width ξ (3*1) F.t
  let W := Mesh.Grid.Window.standard k hk
  let H := Mesh.Grid.heights k D
  let U := Mesh.sample (Mesh.Grid.Net.reading W ν H k) (reportScale α κ) A n
  have hU := Discrete.Change.sample_local (g := reportScale α κ) (n := n) (A := A)
    hν W H hk ht.length ht.depth (C := 102) le_rfl
  have hsym (ω) : (U ω).IsSymm := Mesh.Grid.tensor_symmetric _ _
  have h₀ := Discrete.Cover.Interpolation.reciprocal ht₀
  have hw₀ := mul_nonneg ht.spacing.le (zero_le_one.trans ht.depth)
  have hm := offset_le ht hw.1
  obtain ⟨k',B',hl,_,_⟩ := hlocal
  have p := pair_layout hs hw₁ (hw₂.trans_lt ((lt_div_iff₀ hs.positive).mpr hx))
  refine ⟨Ward.Blur.wordWindow a m _ p.pos (by decide : 0 < 2) h r,
    Ward.Stream.soft r (Ward.Stream.word a (wordRadius a h) ![0,w]),
    rigid_box hs p hr.1 (hw₂.trans h₃) h₂ ht₀,(Ward.Stream.word_curl ..).symm,
    local_velocity hs p hr.1 hw₂ h₁,?_⟩
  refine gradient_estimate hν hU hsym (ℓ := Discrete.Change.radius (reportScale α κ) n)
    (k' := k') (B' := B') hl _ (by decide : 0 < 2) hs p hr.1 hm hr.2
    h₀.1 h₀.2.1 h₀.2.2 hw.1 hw₀ ?_
  intro T he
  simpa only [Real.rpow_one,report] using hv he (fun _ => 0)

theorem tested (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Mesh.Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P)
    (hu : Discrete.Change.Rigid.More.Uniform 2 ν (Mesh.Grid.Window.standard k hk) k D β P)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hδ : ξ < 1/200 * (α/20) * κ)
    (ht : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    (hh : 0 < h) (hh' : h ≤ 1) (B : ℝ) :
    ∀ᶠ t in atTop, Tested hν (trajectory ν k hk D α κ A) ξ h B t := by
  refine tested_of_pointwise hν hk hp (zero_lt_one.trans hA).le hξ hξ₁ hδ hh hh' B ?_
  exact Ward.Radial.pointwise_of_measured hν _ hk hc hr hp hA hsize hβ hP hu
    hξ hξ₁ zero_lt_one hδ ht (by decide : 0 < 2)
    (fun hn hh hℓ => Ward.Radial.kernel_sum hn hh ((by norm_num : (1:ℝ) ≤ 4).trans hℓ))
    (Ward.Radial.probe_estimated hν hp hξ hξ₁ zero_lt_one hδ (by decide : 0 < 2) 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
