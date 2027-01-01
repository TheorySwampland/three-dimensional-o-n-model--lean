module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Word

/-! The projected step preserves every finite word on one neighborhood, even for arbitrary normalized real inputs. -/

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
open Letter.Stationary (Generates)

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

variable (hp : 0 < u)

theorem projected (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hy : AnalyticAt ℝ y 0) (hb : y 0 = S.op.base)
    (h : ∀ M n : ℕ, ∀ hn : n ≤ M, ∀ ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n,
      Control S K ρ hn ψ o y) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 → ∀ V : E, normalized ρ S.η V →
      ∀ t : Letter.Pattern A,
      obs hp S.region.small S.η o (fun _ => update S K V) t (y z) =
        obs hp S.region.small S.η o (fun x => S.action Π₀ x V) t (y z) := by
  let I := {V : A → Mass F u // normalized ρ S.η V} × Letter.Pattern A
  let f := fun i : I =>
    obs hp S.region.small S.η o (fun _ => update S K i.1.val) i.2 ∘ y
  let d := fun i : I =>
    obs hp S.region.small S.η o (fun x => S.action Π₀ x i.1.val) i.2 ∘ y
  have ht := hy.continuousAt.tendsto
  rw [hb] at ht
  have ha : ∀ᶠ z in 𝓝 0, ∀ i : I, AnalyticAt ℝ (f i) z ∧ AnalyticAt ℝ (d i) z := by
    filter_upwards [hy.eventually_analyticAt,ht.eventually S.regular_near] with z hz hu i
    obtain ⟨_,_,_,_,h₁⟩ := Cylinder.geometric S.protect hp S.region.small S.η o
      (U := fun _ => update S K i.1.val) (z := y z) analyticAt_const
    obtain ⟨_,_,_,_,h₂⟩ := Cylinder.geometric S.protect hp S.region.small S.η o
      (hu.action Π₀ i.1.val)
    exact ⟨(h₁ i.2).analytic.comp hz,(h₂ i.2).analytic.comp hz⟩
  have he := Grade.arc_identity hi hg hz ha fun M n hn ψ i =>
    (h M n hn ψ).cylinder_update hp i.1.val i.1.property i.2
  exact he.mono fun _ hz hh V hv t => hz hh (⟨V,hv⟩,t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
