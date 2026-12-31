module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Integral

/-! Pull back a stopped-letter power estimate through the full
probabilistic projection. The numerator, the original denominator
and the unweighted law use the same change of coordinates. -/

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

namespace Window

variable {R : Experiment.Layout m} {j n : ℕ}
    {v v' : Experiment.Rows R B} {h : Experiment.Extends L R n}
    {a : Finset ↥L.nodes}

theorem formula (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (r r' : Experiment.Rows L B) (p : PricesAt B m Z) (D : Finset ↥Z)
    (hl : L.Separate) (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (A : Finset L.Index)
    (δ χ : ℝ) :
    estimate hν t r r' p j D A δ χ ↔
      ∀ f : (↥A → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
        let m := draw ν t r' (f ∘ stopped A b)
        |draw ν t r (Cut.marked (retain p D) b j A f) / draw ν t r (price p b j) - m| ≤
          δ * m^χ := by
  have he (f : (↥A → B) → ℝ) : (law t A (r'.restart t p j hν).base).mean f =
      draw ν t r' (f ∘ stopped A b) :=
    (law_mean t A (r'.restart t p j hν).base f).symm.trans (original hν t r' p j (f ∘ stopped A b))
  have hi (f : (↥A → B) → ℝ) :
      ratio (r.restart t p j hν).base ((retain p D).tilt L b j) (p.tilt L b j) *
        (law t A (r.restart t (retain p D) j hν).weight).mean f =
      draw ν t r (Cut.marked (retain p D) b j A f) / draw ν t r (price p b j) := by
    rw [← denominator hν hl t r p hz]
    exact Cut.weighted_mean hν hl t r p hz A D f
  unfold estimate Weighted
  simp only [he,hi]

theorem shift (hl : L.Separate) (hr : R.Separate)
    (h₁ : Projects ρ h r v) (h₂ : Projects ρ h r' v')
    {S : Finset R.Index} (hs : ∀ x ∈ S, ∃ z, place h z = x)
    (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes)
    (hd : estimate hν t r r' p j D (chosen h S) δ χ) :
    estimate hν t v v' p (n+1+j) D S δ χ := by
  have hz' : ∀ z ∈ Z, (n+1+j+1,z) ∈ R.nodes :=
    fun z h' => h.node (j+1) _ (hz z h')
  rw [formula hν t r r' p D hl hz] at hd
  rw [formula hν t v v' p D hr hz']
  intro f hf
  obtain ⟨g,hg,he⟩ := transfer_test h hs b hf
  have hw := h₁.draw_eq (ν := ν) hr t (price p b (n+1+j)) (price p b j) (cost_eq h hz p b)
  have hm := h₂.draw_eq (ν := ν) hr t (f ∘ stopped S b) (g ∘ stopped (chosen h S) b) he
  have hx := h₁.draw_eq (ν := ν) hr t (Cut.marked (retain p D) b (n+1+j) S f)
    (Cut.marked (retain p D) b j (chosen h S) g)
    (fun w => congrArg₂ (· * ·) (cost_eq h hz (retain p D) b w) (he w))
  dsimp only
  rw [hw,hm,hx]
  exact hd g hg

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
