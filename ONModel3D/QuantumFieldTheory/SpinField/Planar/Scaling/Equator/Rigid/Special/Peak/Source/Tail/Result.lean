module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Sample.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single scale ratio suffices for all chart widths, all probes and all positive parameters in the tested domain. -/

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

variable {ν : State}

theorem tails_cut (hν : IsFreeBoundaryState betaChi ν) :
    ∃ H ≥ (2:ℝ), ∀ {k : ℕ} {α κ A ξ t₀ K D d τ β P : ℝ}
    {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {f : FieldLaw 2 → ℝ}
    {g : Control} {z : ℕ → Sample} {X : ℝ → ℝ → ℝ → Observable}
    {u : Ultrafilter ℕ}
    (hk : 4 ≤ (k:ℝ))
    (_hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Construction.Mesh.Rotation.Control ν R N)
    (_hr : Construction.Mesh.Root.Nets.Planes ν α) (_hp : Parameters α κ) (_hA : 1 < A)
    (_hsize : κ*A*3 < 1) (_hβ : 0 < β) (_hP : 0 < P)
    (_hu : Discrete.Change.Rigid.More.Uniform 2 ν (Construction.Mesh.Grid.Window.standard k hk)
      k D β P)
    {W : Template (signal (trajectory ν k hk D α κ A))}
    (_h : Table (trajectory ν k hk D α κ A) W α κ ξ t₀ K)
    (_hw : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ)
    {E : Correction Y F O f (signal (trajectory ν k hk D α κ A)) t₀}
    (_hξ : E.β+E.β < ξ)
    (_hf : Family g ν Y O' (fun t => vector (spacing t) (trajectory ν k hk D α κ A t))
      (signal (trajectory ν k hk D α κ A)) t₀ E.β τ X) (_hO : O ⊆ O')
    (_hz : ∀ i, Sample.Valid E (z i)) (_ht : Tendsto (Sample.depth ∘ z) atTop atTop)
    (_hv : Tendsto (Sample.ν ∘ z) atTop (𝓝 0)) (_hul : (u : Filter ℕ) ≤ atTop)
    (_Z : Mixed.Table u ν (fun i => (z i).j) (stepReading E z (atVisit X z)))
    {a c l B : ℝ} (_ha : 0 < a) (_hac : a ≤ c) (_hg : 16*c ≤ g.c)
    (_hd : 0 < d) (_hdc : H*d ≤ c) (_hl : 0 < l) (_hB : 0 < B)
    {L : LengthPair},
    let V := fun t => vector (spacing t) (trajectory ν k hk D α κ A t)
    let w := limits E z a c d l B
    let H := frame ν V X z w
    let size := Sample.size E ∘ z
    ∀ q ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] q) →
      (∀ᶠ h in 𝓝[>] (0 : ℝ), Separated u L H w size (Prod.fst ∘ y) (Prod.snd ∘ y) q.1 q.2 h) →
      ∀ ε > 0, ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
        Tails u H w size (Prod.fst ∘ y) (Prod.snd ∘ y) ε n h := by
  obtain ⟨T⟩ := Equator.Quiet.Profile.Insertion.rate hν
  refine ⟨Tail.Sampling.factor (order T),factor_le (Tail.Scale.order_pos T),?_⟩
  intro k α κ A ξ t₀ K D d τ β P Y F O O' f g z X u hk hc hr hp hA hsize hβ hP hu W h hw E
    hξ hf hO hz ht hv hul Z a c l B ha hac hg hd hdc hl hB L
  exact tails_of_rate T hν hk hc hr hp hA hsize hβ hP hu h hw hξ hf hO hz ht hv hul Z
    ha hac hg hd hdc hl hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
