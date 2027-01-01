module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Slide

/-! Two fixed finite letter tables have the same upper marginal.
This follows by uniqueness of the limit on the true common trials,
without any stationarity claim about a trial before its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Physical.Window (region shortRows Projects)
open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} [l.NeBot]
    {Λ : ι → Finset Site} {j : ℕ} {depth : ι → ℕ}
    {v : ∀ i, Experiment.Rows ((region L (Λ i)).grow (depth i+1)) B}
    {p₀ : ∀ i, Experiment.Rows (region L (Λ i)) B}
    {K : ↥(L.grow (j+1)).nodes → Word B m → Law B}
    {K₀ : ↥L.nodes → Word B m → Law B}
    {P₁ : (↥(L.grow (j+1)).leaf → Word B m) → ℝ}
    {P₀ : (↥L.leaf → Word B m) → ℝ}

def Marginal (L : Experiment.Layout m) (j : ℕ) (H : Word B m → Law B)
    (P₁ : (↥(L.grow (j+1)).leaf → Word B m) → ℝ)
    (K : ↥(L.grow (j+1)).nodes → Word B m → Law B)
    (P₀ : (↥L.leaf → Word B m) → ℝ) (K₀ : ↥L.nodes → Word B m → Law B) :=
  ∀ f : (L.Index → B) → ℝ, value P₁ K (f ∘ crop L j) = value P₀ K₀ f ∧
    value P₁ (fun _ => H) (f ∘ crop L j) = value P₀ (fun _ => H) f

theorem coarse (t : Balance.Track B ρ J b G) (hl : L.Separate)
    (hk : ∀ᶠ i in l, j < depth i)
    (hp : ∀ᶠ i in l, Projects ρ ((region L (Λ i)).embedding (depth i)) (p₀ i) (v i))
    (hu : ∀ᶠ i in l, Unpriced ρ (v i) (depth i))
    (hc : Converges ν ρ.kernel l (L.grow (j+1)) Λ
      (fun i => shortRows L (Λ i) j (depth i) (v i) ρ.kernel) P₁ K)
    (hb : Converges ν ρ.kernel l L Λ p₀ P₀ K₀) :
    Marginal L j ρ.kernel P₁ K P₀ K₀ := by
  intro f
  constructor
  · refine tendsto_nhds_unique ((hc.draw t (f ∘ crop L j)).congr' ?_) (hb.draw t f)
    filter_upwards [hk,hp,hu] with i hi he hs
    exact (project_both t hl hi he hs f).1
  refine tendsto_nhds_unique ((hc.restored.draw t (f ∘ crop L j)).congr' ?_) (hb.restored.draw t f)
  filter_upwards [hk,hp,hu] with i hi he hs
  exact (project_both t hl hi he hs f).2

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
