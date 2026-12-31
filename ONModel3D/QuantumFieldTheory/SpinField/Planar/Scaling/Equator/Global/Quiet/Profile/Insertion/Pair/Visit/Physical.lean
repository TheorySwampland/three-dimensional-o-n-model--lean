module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Construct the common two-hole window from an actual lattice
visit. The only asymptotic choices are the small rate threshold
and a lower bound on the depth. -/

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

theorem pair_window (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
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
    {B p : ℝ} (S : Shell ν B g) (hd : 0 < d) (hg : 16*d ≤ g.c) (hp' : 0 < p) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    ∃ C > (0:ℝ), ∃ ε > (0:ℝ), ∃ N : ℝ, ∀ y : Sample, Sample.Valid E y →
      N ≤ y.depth → y.ν ≤ ε →
      let M := atStep E y
      let l := exp (-(d*M))
      (atSample ν V X y (l^2)).PairWindow S M (Sample.size E y) y.ν l C p y.L ∧
        τ ≤ y.L ∧ ∀ t ∈ Icc y.L (y.j:ℝ), Y t ∈ O' := by
  intro V
  obtain ⟨C,hC,ε,he,N,h₀⟩ := control hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO
    Rigid.Special.Source.Reference.test_bump
  refine ⟨C*(1+exp p/p),by positivity,?_⟩
  apply deep
  intro z hz ht hv
  obtain ⟨_,_,h₁⟩ := windows (g := g) hν hk hp (zero_lt_one.trans hA).le h hw
  have h₂ := span hξ hz ht hd hg
  have h₃ : Tendsto (fun i => ((z i).j:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hz i).depth_le) ht
  have h₄ := window_count hν (by linarith only [E.power,hξ,h.unit] : E.β < 1)
    hp' hC he h₀ hz ht hv
  filter_upwards [h₃.eventually h₁,h₂,hf.eventually_sample hO (E := E) rfl hz ht hv,
    fine S V X hz ht hd hg,h₄,(tendsto_atStep hz ht).eventually_ge_atTop 0,
    eventual_allowance (div_pos g.rate (by norm_num : (0:ℝ) < 8)) hz ht hv,
    hv.eventually_le_const (half_pos S.holder.1),ht.eventually_ge_atTop (max τ 0)]
    with i hi hs hpr hready hcount hm ha hq hdep
  intro M l
  have ho := (hi hs).1
  let R := atSample ν V X (z i) (l^2)
  have ht₀ : τ ≤ (z i).L := (max_le_iff.mp hdep).1.trans (min_le_left ..)
  have ht₁ : 0 ≤ (z i).R - ((z i).j+1:ℕ) :=
    (max_le_iff.mp hdep).2.trans ((min_le_right ..).trans (min_le_right ..))
  have ht₂ := (Nat.cast_le.mpr (Nat.le_succ (z i).j) : ((z i).j:ℝ) ≤ ((z i).j+1:ℕ)).trans
    (sub_nonneg.mp ht₁)
  have hch := chain_of_primitive (F := R) S.T ho.time hpr g.cost_pos.le (hz i).size_pos.le
    ⟨(hz i).1.1.le,(hz i).2.1⟩ le_rfl ho.room (mul_nonneg g.rate.le hm)
    hs.inner ho.polar ho.read
  refine ⟨⟨hready.1,hch,hq,hm,?_,?_,le_rfl,hready.2.1,hready.2.2.1,hpr.scalar,
    hready.2.2.2,fun s hh => hcount _ s hh⟩,ht₀,
    fun t hy => hO ((hz i).2.2.2.2 _ ⟨hy.1,hy.2.trans ht₂⟩)⟩
  · rwa [show g.c*M/8 = g.c/8*M by ring]
  · exact exp_le_exp.mpr (neg_le_neg (by linarith only [hs.room,hs.positive]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
