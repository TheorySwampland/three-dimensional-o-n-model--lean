module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Price
import Mathlib.Tactic.Linarith

/-! Use one free-spin estimate for every mixture of deep hits and
bounded letter reports. No comparison with the tilted law is needed
for these local marginal expectations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)
open NonGaussian ProbabilityTheory

local notation "Σ₂" => SpinConfiguration 2

variable {T I B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [MeasurableSpace B] [∀ i, MeasurableSpace (A i)]
    {L : Layout T} {ν : ProbabilityMeasure Σ₂} {r₀ : ℕ} {S : Finset T}

variable {u : Region L I r₀} {K : Ordered I A B} {r : Σ₂ → B}
    {ρ : Measure (B × (∀ i, A i))}

variable {H z a ε : ℝ} {Z : Survey T (B × (∀ i, A i))} {μ : Measure (B × (∀ i, A i))}

theorem Region.Fits.deep (h : u.Fits r K) (hν : IsFreeBoundaryState betaChi ν)
    (hs : Sample ν r K ρ)
    (hp : Price ν r₀ H z) (hz : 4*a ≤ z) (he : ε ≤ exp (-H))
    (hj : ∀ i, L.pivot ≤ L.level i → Bounded (Z.hit i) ∧ u.Uses r i (Z.hit i) ∧
      (∫ x, Z.hit i x ∂ρ) ≤ exp (-H))
    (hr : ∀ i, L.pivot ≤ L.level i → L.level i ≤ L.last →
      ∀ f, Z.report i f → u.Uses r i f) :
    Deep Z L μ ρ ε (exp (-a)) := by
  intro I ha hi g hg
  have aux (i) (h : i ∈ I) : Bounded (g i) ∧ u.Uses r i (g i) ∧
      (∫ x, g i x ∂ρ) ≤ exp (-H) := by
    rcases hg i h with hx|hx
    · rw [hx]
      exact hj i (hi i h)
    refine ⟨hx.bounded,hr i (hi i h) hx.upper _ hx.record,?_⟩
    have hs := hx.small
    rw [reference,ite_eq_right (not_lt.mpr (hi i h))] at hs
    exact hs.trans he
  refine (hp (h.local_product hν hs ha (fun i h => (aux i h).1)
    (fun i h => (aux i h).2.1)) (fun i h => (aux i h).2.2)).trans ?_
  rw [pow_mul,← Real.exp_natCast_mul 4 (-a)]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by push_cast; linarith)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
