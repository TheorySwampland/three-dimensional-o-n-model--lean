module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Output

/-! The exact finite child-matrix reading is simultaneous in the real alphabet and every finite test. -/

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

open Recovery.Seed (children factors covers_next)

variable (hp : 0 < u) [Nonempty A]

theorem full_entries
    (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hy : AnalyticAt ℝ y 0)
    (h : ∀ M n : ℕ, ∀ hn : n ≤ M, ∀ ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n,
      Control S K ρ hn ψ o y) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 → ∀ V : E, ∀ t : Letter.Pattern A,
      obs hp S.region.small S.η o (fun _ => update S K V) t (y z) =
      ∑ a : ↥(children m S.r t.1) → A, factors K t (covers_next m S.r t.1) a *
        obs hp S.region.small S.η o (fun _ => V) ⟨_,a⟩ (y z) := by
  let I := (A → Mass F u) × Letter.Pattern A
  let f (i : I) := obs hp S.region.small S.η o (fun _ => update S K i.1) i.2 ∘ y
  let t (i : I) (a : ↥(children m S.r i.2.1) → A) :=
    obs hp S.region.small S.η o (fun _ => i.1) ⟨_,a⟩ ∘ y
  let w (i : I) := factors K i.2 (covers_next m S.r i.2.1)
  let d (i : I) (z : ι → ℝ) := ∑ a, w i a * t i a z
  have ht {z} (hz : AnalyticAt ℝ y z) (i : I) (a) : AnalyticAt ℝ (t i a) z := by
    obtain ⟨_,_,_,_,he⟩ := Cylinder.geometric S.protect hp S.region.small S.η o
      (U := fun _ => i.1) (z := y z) analyticAt_const
    exact (he _).analytic.comp hz
  have ha : ∀ᶠ z in 𝓝 0, ∀ i : I, AnalyticAt ℝ (f i) z ∧ AnalyticAt ℝ (d i) z := by
    filter_upwards [hy.eventually_analyticAt] with z hz i
    obtain ⟨_,_,_,_,he⟩ := Cylinder.geometric S.protect hp S.region.small S.η o
      (U := fun _ => update S K i.1) (z := y z) analyticAt_const
    exact ⟨(he _).analytic.comp hz,Finset.analyticAt_fun_sum _
      fun a _ => analyticAt_const.mul (ht hz i a)⟩
  have hh := Grade.arc_identity hi hg hz ha fun M n hn ψ i =>
    ((h M n hn ψ).output_arc hp (U := fun _ => i.1) analyticAt_const i.2).trans
      (Germ.specialize_weighted ψ (w i) (t i) (ht hy i)).symm
  exact hh.mono fun _ hz hv V t => hz hv (V,t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
