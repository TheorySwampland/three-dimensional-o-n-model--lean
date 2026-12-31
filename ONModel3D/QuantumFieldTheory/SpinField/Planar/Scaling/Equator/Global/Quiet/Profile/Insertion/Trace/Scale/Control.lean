module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An actual uniform amplitude bound for the fixed-hole count
and all fixed smooth derivatives of the magnetic scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (Raw vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Primitive (Control Family)
open Window.Ramp.Budget.Plan.Scale (State growth_of_contact)
open Rigid.Special.Source (primitive_error)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (threshold outer)
open Rigid.Special.Source.Reference renaming spread → spanBound
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

theorem control (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Construction.Mesh.Rotation.Control ν R N)
    (hr : Construction.Mesh.Root.Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A)
    (hsize : κ*A*3 < 1) (hβ : 0 < β) (hP : 0 < P)
    (hu : Discrete.Change.Rigid.More.Uniform 2 ν (Construction.Mesh.Grid.Window.standard k hk)
      k D β P)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    {j : ℝ → ℝ} (hj : Rigid.Special.Source.Reference.Test j) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ δ → Calibrated ν V X j y (C*Sample.size E y) := by
  intro V
  apply calibrated_uniform
  intro z hz ht hv
  let d := g.c/16
  have hd : 0 < d := div_pos g.rate (by norm_num)
  have hd' : 16*d ≤ g.c := by unfold d; linarith
  have hd₀ : d ≤ g.c := by linarith only [hd,hd']
  let w : ℕ → Rigid.Special.Source.Lattice.Window := fun _ => ⟨1,1,1,1,1⟩
  let R := sampled ν V X z w
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hcal := calibration hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO hz ht hv hul w hd hd'
  have htr := trace_bound hν hf hO hz ht hv hul w ⟨hd,hd₀⟩
  obtain ⟨B,hB,hb⟩ := Rigid.Special.Source.Reference.derivative_bound hcal htr
    (.of_forall fun i => (hz i).size_pos) one_pos hj
  obtain ⟨T⟩ := rate hν
  obtain ⟨_,_,h₁⟩ := windows (g := g) hν hk hp (zero_lt_one.trans hA).le h hw
  have h₂ := span hξ hz ht hd hd'
  have h₃ : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  let M := fun i => atStep E (z i)
  let y := fun i => exp (-(d*M i))
  have hy : Tendsto y u (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atStep hz ht).const_mul_atTop hd)).mono_left hul,.of_forall fun _ => exp_pos _⟩
  have hx : ∀ᶠ i in u, exp (-(g.c*M i)) ≤ Sample.size E (z i) := by
    refine Eventually.filter_mono hul ?_
    filter_upwards [(primitive_error hz ht hv g.rate).eventually_le_const one_pos] with i hi
    exact (div_le_one (hz i).size_pos).mp hi
  have hch : ∀ᶠ i in u, (R i).Chain T g.cost (Sample.size E (z i)) (z i).ν (g.c*M i) (y i) 1 := by
    refine Eventually.filter_mono hul ?_
    filter_upwards [h₃.eventually h₁,h₂,hf.eventually_sample hO (E := E) rfl hz ht hv]
      with i hi hs hp'
    have he := (hi hs).1
    exact chain_of_primitive (F := R i) T he.time hp' g.cost_pos.le (hz i).size_pos.le
      ⟨(hz i).1.1.le,(hz i).2.1⟩ le_rfl he.room
      (by linarith only [hs.positive,hs.room]) hs.inner he.polar he.read
  obtain ⟨H,hH,hh⟩ := unit_coefficient (r := Sample.ν ∘ z) hcal htr hy hx
    g.cost_pos.le (.of_forall fun i => (hz i).2.1) hch
  refine ⟨max H B,hH.trans_le (le_max_left ..),?_⟩
  filter_upwards [hh,hb] with i hi hj' s hs
  exact ⟨fun _ => (hi s hs).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
    (hz i).size_pos.le),(hj' s hs).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (hz i).size_pos.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
