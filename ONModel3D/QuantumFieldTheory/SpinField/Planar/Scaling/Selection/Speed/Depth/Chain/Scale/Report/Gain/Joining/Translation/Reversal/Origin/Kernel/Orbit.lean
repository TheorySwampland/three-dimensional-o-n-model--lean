module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel.Stationary

/-! On the stationary locus all exterior readings agree in one neighborhood. Uniform analyticity here is pointwise in the exterior, on one common set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel

open Network Network.Flow Finset Filter
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing complexSeries)
open Slot (Mass)
open Scaling.Selection.Letter.Period
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery
open Scaling.Selection.Letter.Period.Magnetic.Germ (formal specialize)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Planar.Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {u Δ σ : ℝ} {n m d M : ℕ}
    {S : Report.Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A} {o : F.Tables}
    {D : Fin d → MvPowerSeries (Fin d) ℝ}
    {ξ : (Fin d → ℝ) → Table.Map F.Tone} {γ : ℝ → Fin d → ℝ}
    {Y : A → Mass F u} {B : Table.Map F.Tone → A → Mass F u}
    {O : Flow.Family} (hO : Exterior F u O)
    (hb : S.Branch (Initial.Orbit.project ρ) Y B)

local notation "U" => B ∘ ξ
local notation "Ψ" => Slot.pairing S.protect S.region.small S.η O o

set_option maxHeartbeats 1300000

variable {τ : Type} [Fintype τ] {g : τ → (Fin d → ℝ) → ℝ}
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin d) (D i)) g)
    (hg : ∀ j, AnalyticAt ℝ (g j) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (D i) = 0)
    (hC : ∀ M n : ℕ, ∀ hn : n ≤ M, ∀ ψ : QuotientRing (Fin d) D M →ₐ[ℝ] RealJet n,
      Full.Step.Control S K ρ hn ψ o ξ)

include hb hi hg hz hC in
theorem stationary_eq :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 → ∀ W, Exterior F u W → ∀ c,
      Slot.pairing S.protect S.region.small S.η W o (ξ z) (Full.update S K (U z) c) =
        Slot.pairing S.protect S.region.small S.η W o (ξ z) (U z c) := by
  let ψ₀ : QuotientRing (Fin d) D 0 →ₐ[ℝ] RealJet 0 :=
    (Algebra.ofId ℝ (RealJet 0)).comp
      (UniqueCFT.Rigidity.Arc.QuotientRing.residue D 0 hz)
  let I := {W : Flow.Family // Exterior F u W} × A
  let f := fun i : I => fun z => Slot.pairing S.protect S.region.small S.η i.1.val o (ξ z)
    (Full.update S K (U z) i.2)
  let h := fun i : I => fun z => Slot.pairing S.protect S.region.small S.η i.1.val o (ξ z)
    (U z i.2)
  have ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (f i) z ∧ AnalyticAt ℝ (h i) z :=
    (stationary_analytic hb (hC 0 0 le_rfl ψ₀)).mono fun _ ha i => ha i.1.val i.2
  have he := Grade.arc_identity hi hg hz ha fun M n hn ψ i =>
    stationary_coeff i.1.property hb (hC M n hn ψ) i.2
  exact he.mono fun _ h₀ hg W hW c => h₀ hg (⟨W,hW⟩,c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Kernel
end
