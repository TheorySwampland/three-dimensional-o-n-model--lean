module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Agreement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single limiting stopped alphabet gives bounds for every
finite test, even when that test changes with the restart. This
argument needs only the two normalized expectations. -/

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

open Filter
open scoped Topology

variable {ι : Type*} {l : Filter ι} {W : ι → Finset Site} {R₀ : ∀ i, Experiment.Rows (region L (W i)) B}

def Limit (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : Balance.Track B ρ J b G)
    (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site)
    (R₀ : ∀ i, Experiment.Rows (region L (W i)) B) (p : PricesAt B m Z) (j : ℕ)
    (D : Finset ↥Z) (A : Finset L.Index) (δ χ : ℝ) :=
  ∃ (α : ℝ) (P Q : Law (↥A → B)),
    Weighted α P Q (δ/8) χ ∧
    (∀ f, Tendsto (fun i => draw ν t (R₀ i) (Cut.marked (L := region L (W i)) (retain p D) b j A f) /
      draw ν t (R₀ i) (price p b j)) l (𝓝 (α * P.mean f))) ∧
    (∀ f, Tendsto (fun i => draw ν t (restore (R₀ i) ∅ ρ.kernel) (f ∘ stopped (L := region L (W i)) A b)) l
      (𝓝 (Q.mean f)))

private def probe {Y : Type} (x y : Y) : ℝ := if y = x then 1 else 0

private theorem atom {Y : Type} [Fintype Y] (P : Law Y) (x : Y) :
    P.mean (probe x) = P.mass x := by
  simp [probe,Law.mean]

theorem Limit.eventually (h : Limit ν t l L W R₀ p j D A δ χ)
    (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes) (hd : 0 < δ) (hχ : 0 ≤ χ) (hu : χ ≤ 1) :
    ∀ᶠ i in l, estimate hν t (R₀ i) (restore (R₀ i) ∅ ρ.kernel) p j D A δ χ := by
  obtain ⟨α,P,Q,h,hp,hq⟩ := h
  let a := fun i => ratio ((R₀ i).restart t p j hν).base
    ((retain p D).tilt (region L (W i)) b j) (p.tilt (region L (W i)) b j)
  let p' : ι → Law (↥A → B) := fun i => law (L := region L (W i)) t A ((R₀ i).restart t (retain p D) j hν).weight
  let q' : ι → Law (↥A → B) := fun i => law (L := region L (W i)) t A ((restore (R₀ i) ∅ ρ.kernel).restart t p j hν).base
  have hx (x) : Tendsto (fun i => a i * (p' i).mass x) l (𝓝 (α * P.mass x)) := by
    let f := probe x
    rw [← atom P x]
    refine (hp f).congr' (.of_forall fun i => ?_)
    dsimp only
    rw [← denominator hν (separate L (W i) hl) t (R₀ i) p hz,← atom (p' i) x]
    exact (Cut.weighted_mean hν (separate L (W i) hl) t (R₀ i) p hz A D f).symm
  have hy (x) : Tendsto (fun i => (q' i).mass x) l (𝓝 (Q.mass x)) := by
    let f := probe x
    rw [← atom Q x]
    refine (hq f).congr' (.of_forall fun i => ?_)
    dsimp only
    let r := restore (R₀ i) ∅ ρ.kernel
    rw [← atom (q' i) x]
    exact (original hν t r p j (f ∘ stopped (L := region L (W i)) A b)).symm.trans
      (law_mean (L := region L (W i)) t A (r.restart t p j hν).base f)
  have he : (δ/8 + δ/8 + δ/8)*2^χ ≤ δ := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
    rw [Real.rpow_one] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ δ/8+δ/8+δ/8)).trans (by linarith)
  filter_upwards [h.eventually (by positivity) hχ hu (by positivity : 0 < δ/8) hx hy] with i hi
  exact estimate.weaken (L := region L (W i)) (t := t) (hν := hν) (p := p) (k := j) (D := D) (A := A)
    (r := R₀ i) (r' := restore (R₀ i) ∅ ρ.kernel) hi he

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
