module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Replace

/-! A full cylinder can replace every letter by its projected update without changing any finite real arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Slot (Mass)
open Report (Step Active Mode)
open Recovery.Local (letter multiply)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Filter
open scoped Classical Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry (Group3)
open Magnetic.Germ (specialize formal)

variable {κ ι A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u Δ σ : ℝ} {n m : ℕ}
    {S : Report.Step F u Δ σ m A Θ}
local notation "E" => (A → Mass F u)

variable [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (ι → ℝ) → Table.Map F.Tone}
    {τ : Type} [Fintype τ] {g : τ → (ι → ℝ) → ℝ}

local notation "Π₀" => Initial.Orbit.project (F := F) (u := u) ρ
local notation "obs" => Cylinder.observation S.protect

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable (C : Control S K ρ hn ψ o y) (hp : 0 < u)

include C in
theorem Control.cylinder_congr {U V : Table.Map F.Tone → A → Mass F u}
    (hu : AnalyticAt ℝ (U ∘ y) 0) (hv : AnalyticAt ℝ (V ∘ y) 0)
    (he : expand hn ψ (U ∘ y) - expand hn ψ (V ∘ y) ∈
      letterKernel (exteriorRead hn ψ S.protect S.region.small S.η o y))
    (t : Letter.Pattern A) :
    specialize ψ (formal (obs hp S.region.small S.η o U t ∘ y)) =
      specialize ψ (formal (obs hp S.region.small S.η o V t ∘ y)) := by
  have hc := C.chartAt S.region.small
  have hm := Local.Level.word hc hc C.invariant (Cylinder.layout F t.1 hp S.region.small)
    S.protect S.region.small he (fun i => t.2 (t.1.equivFin.symm i))
  have hh := mem_kernel.mp hm _ (exterior_empty F u)
  rw [pair_sub,sub_eq_zero,cylinder_read S.protect hn ψ S.region.small o C.analytic hp hu,
    cylinder_read S.protect hn ψ S.region.small o C.analytic hp hv] at hh
  exact hh

include C in
theorem Control.cylinder_update (V : E) (hv : normalized ρ S.η V) (t : Letter.Pattern A) :
    specialize ψ (formal (obs hp S.region.small S.η o (fun _ => update S K V) t ∘ y)) =
      specialize ψ (formal (obs hp S.region.small S.η o (fun x => S.action Π₀ x V) t ∘ y)) := by
  refine C.cylinder_congr hp (U := fun _ => update S K V)
    (V := fun x => S.action Π₀ x V) analyticAt_const
    (C.next_analytic (fun _ => V) analyticAt_const) ?_ t
  exact C.one_step (U := fun _ => V) analyticAt_const (Eventually.of_forall fun _ => hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
