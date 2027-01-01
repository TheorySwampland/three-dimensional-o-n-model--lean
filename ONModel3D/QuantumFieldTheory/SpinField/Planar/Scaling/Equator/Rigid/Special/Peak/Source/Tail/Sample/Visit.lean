module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Reference.Visit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The measured visits realize the marked trial. The angular cutoff and the upper field cutoff can be chosen independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter Critical Real Set NonGaussian Stress.Fixed
open Construction.Mesh (Parameters)
open Selection.Observation.Estimate
open Discrete (vector signal)
open Discrete.Change.Coarse (trajectory)
open Selection.Speed (spacing)
open Peak Peak.Curvature
open Peak.Wall (Table Template)
open Equator.Quiet.Profile.Primitive (Control Family)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame.Visit (windows span)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Motion (WindowBound LengthPair window_bound)
open Tail.Scale (order)
open Tail.Sampling (factor_le)
open scoped Topology

variable {ν : State} {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}

variable {T : Equator.Quiet.Profile.Insertion.Rate ν}

theorem tail_visit (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hp : Parameters α κ) (hA : 1 < A)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (hξ : E.β+E.β < ξ)
    (hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (hO : O ⊆ O')
    (hz : ∀ i, Sample.Valid E (z i)) (ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (hul : (u : Filter ℕ) ≤ atTop)
    {a c l : ℝ} (ha : 0 < a) (hac : a ≤ c) (hg : 16*c ≤ g.c)
    (hd : 0 < d) (hdc : Tail.Sampling.factor (order T)*d ≤ c) (hl : 0 < l) (B' : ℝ) :
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    let w := limits E z a c d l B'
    Tail.Sampling.Trial u ν (frame ν V X z w) w (Sample.size E ∘ z) (Sample.ν ∘ z)
      (fun i => atStep E (z i)) g (order T) d := by
  intro V w
  have hc := ha.trans_le hac
  have hm : Tendsto (fun i => atStep E (z i)) u atTop := (tendsto_atStep hz ht).mono_left hul
  have hd' := (mul_le_mul_of_nonneg_right (factor_le (Tail.Scale.order_pos T)) hd.le).trans hdc
  obtain ⟨hu,hv',ho⟩ := Cloud.holes hz ht hul ha hac d l B'
  exact ⟨Cloud.setup hν hf hO hz ht hv hul hc a d l B',
    Cloud.smooth_radius hz ht hul (by linarith only [hg,g.small] : 16*c ≤ 1) ν V X a d l B',
    hm,⟨hd.le,by linarith only [hd',hg,g.small]⟩,fun _ => rfl,
    tendsto_exp_atTop.comp (hm.const_mul_atTop hl),hu,hv',fun _ => rfl,ho,hv.mono_left hul,
    fun i => (hz i).1.1.le,Cloud.sampled_slice hν hk hp (zero_lt_one.trans hA).le
      h hw hξ hf hO hz ht hv hul hc hg a d l B',
    (visit_primitive hf hO hz ht hv).filter_mono hul,
    Tail.Sampling.span hm (Tail.Scale.order_pos T) hd hdc hg (fun _ => rfl) (fun _ => rfl)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
