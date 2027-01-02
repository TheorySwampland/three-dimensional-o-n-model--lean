module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Real

/-! Read the full unprojected update as a sum of likelihoods against all child entries in every finite real jet. -/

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

open Recovery.Seed (GridReads children factors covers_next)
open Recovery.Local.Probe (labels)

variable (C : Control S K ρ hn ψ o y) (hp : 0 < u)
    {U : Table.Map F.Tone → A → Mass F u}
    (hU : AnalyticAt ℝ (U ∘ y) 0)
local notation "P₀" => exteriorRead hn ψ S.protect S.region.small S.η o y
local notation "read₀" => fun c => specialize ψ
  (formal (Cylinder.observation S.protect hp S.region.small S.η o U c ∘ y))

include C hU in
theorem Control.grid_values :
    GridReads S.η S.protect S.region.small (expand hn ψ (U ∘ y)) P₀ read₀ := by
  intro D d hd L hg c
  refine (grid_read (C.chartAt S.region.small) C.invariant S.protect S.region.small hp
    D hd L (Cylinder.layout F D hp S.region.small) hg ⟨fun _ => rfl,fun _ => rfl⟩ _).trans ?_
  exact cylinder_read S.protect hn ψ S.region.small o C.analytic hp hU D c

include C hU in
theorem Control.output_arc [Nonempty A] (t : Letter.Pattern A) :
    specialize ψ (formal (obs hp S.region.small S.η o (update S K ∘ U) t ∘ y)) =
      ∑ a : ↥(children m S.r t.1) → A,
        algebraMap ℝ (Jet ℂ n) (factors K t (covers_next m S.r t.1) a) *
          specialize ψ (formal (obs hp S.region.small S.η o U ⟨_,a⟩ ∘ y)) := by
  have ha : AnalyticAt ℝ ((update S K ∘ U) ∘ y) 0 := (Full.analytic _ _ _).comp hU
  have hh := cylinder_read (η := S.η) S.protect hn ψ S.region.small o C.analytic hp ha t.1 t.2
  refine hh.symm.trans ?_
  have he (a : A) : letter (expand hn ψ ((update S K ∘ U) ∘ y)) a =
      Full.output S K (expand hn ψ (U ∘ y)) a :=
    Full.output_eq S K hn ψ hU a
  simp only [he]
  exact Seed.word_sum S K (C.chartAt S.region.small) C.invariant hp _
    (C.grid_values hp hU) t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
