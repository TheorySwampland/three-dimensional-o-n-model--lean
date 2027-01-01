module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Law

/-! Pass the stationary weighted comparison through the two copies
of the projected experiment. The disappearing numerator factors
leave the original normalizing sum unchanged. -/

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

open Filter
open Physical.Window (region)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {W : ι → Finset Site}
    {R : ∀ i, Experiment.Rows (region L (W i)) B}
    {P₀ : (↥L.leaf → Word B m) → ℝ} {K : ↥L.nodes → Word B m → Law B}

variable {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes}

def Comparison (H : Word B m → Law B) (P : (↥L.leaf → Word B m) → ℝ)
    (K : ↥L.nodes → Word B m → Law B)
    (hp : ∀ x, 0 < P x) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z)
    (A : Finset L.Index) (ε χ : ℝ) :=
  Weighted (value P K (cost (retain p D) hz) / value P K (cost p hz))
    (law K hp (cost_pos (retain p D) hz) A)
    (law (fun _ => H) hp (fun _ => zero_lt_one) A) ε χ

theorem Converges.denominator (h : Converges ν ρ.kernel l L W R P₀ K)
    (t : Balance.Track B ρ J b G) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Tendsto (fun i => Window.draw ν t (R i) (Window.price p b k)) l
      (𝓝 (value P₀ K (cost p hz))) := by
  have hh := h.priced t p hz ∅ (fun _ => 1)
  simp only [mul_one] at hh
  refine hh.congr' (.of_forall fun i => congrArg (Window.draw ν t (R i)) ?_)
  funext w
  exact mul_one _


theorem Converges.transfer [l.NeBot] (h : Converges ν ρ.kernel l L W R P₀ K)
    (t : Balance.Track B ρ J b G) (hp : ∀ x, 0 < P₀ x)
    (hC : Comparison ρ.kernel P₀ K hp p hz D A (δ/8) χ) :
    Window.Limit ν t l L W R p k D A δ χ := by
  refine ⟨_,_,_,hC,?_,?_⟩
  · intro f
    rw [law_mean,div_mul_eq_mul_div,mul_div_cancel₀ _
      (value_pos K hp (cost_pos (retain p D) hz)).ne']
    exact (h.priced t (retain p D) hz A f).div (h.denominator t p hz)
      (value_pos K hp (cost_pos p hz)).ne'
  intro f
  have he := Converges.total (fun _ => ρ.kernel) h.restored t
  rw [law_mean,he,div_one]
  simp only [one_mul]
  exact h.restored.draw t (fun y => f (A.restrict y))

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
