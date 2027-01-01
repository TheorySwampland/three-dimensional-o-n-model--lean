module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Separate

/-! Construct the conditional product at the stops from the real
magnetic law. A stopped node has the private lower bound of its
last channel independently of the underlying magnetic sample. -/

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

open Critical
open Experiment.Reading (regroup)
open Physical.Window (region chosen)

variable (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    {κ : ℝ}

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem private_floor {H : Word B m → Law B} (hk : ∀ w y, κ ≤ (H w).mass y)
    (ω : Field 2) (z : ↥L.nodes) (y : B) :
    κ ≤ (Cut.signal (fixedRows P₁ L H ω) H (Cut.neutral L) (.inr z)).mass y := by
  have hh (q : Law (Word B m)) : κ ≤ (q.bind H).mass y := by
    rw [Law.bind_mass]
    exact (q.mean_const κ).symm.le.trans (q.mean_mono fun w => hk w y)
  rcases z with ⟨⟨_|i,z⟩,hz⟩ <;> exact hh _

def signals (L : Experiment.Layout m) (H : Word B m → Law B) (A : Finset L.Index)
    (ω : Field 2) (i : ↥A) :=
  Cut.signal (fixedRows P₁ L H ω) H (Cut.neutral L) i.val

theorem base (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (hd : (A : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j)))
    (hκ : 0 < κ) (hu : κ ≤ 1) (hk : ∀ w y, κ ≤ (ρ.kernel w).mass y) :
    Base μ.toMeasure (signals P₁ L ρ.kernel A)
      (law (L := L) (fun _ => ρ.kernel) (sensor_pos (regroup P₁ m) μ L.leaf)
        (fun _ => zero_lt_one) A) κ := by
  refine ⟨hκ,hu,?_,fun i y => signal_measurable P₁ L hl t i.val y,?_⟩
  · rintro ω ⟨x,hx⟩ y
    obtain ⟨z,rfl⟩ := ha x hx
    exact private_floor P₁ hk ω z y
  intro f
  rw [law_mean,fixed_value P₁ L t,fixed_value P₁ L t]
  have he (ω : Field 2) :
      (((fixedRows P₁ L ρ.kernel ω).book t).law (Cut.neutral L)).mean
        ((fun _ => (1:ℝ)) ∘ extract b) = 1 :=
    Law.mean_const _ _
  simp only [he,integral_const,probReal_univ,one_smul,div_one,one_mul]
  exact integral_congr_ae (.of_forall fun ω =>
    ((Cut.independent hl t (fixedRows P₁ L ρ.kernel ω) (Cut.neutral L) hd).image.mean f).symm)

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
