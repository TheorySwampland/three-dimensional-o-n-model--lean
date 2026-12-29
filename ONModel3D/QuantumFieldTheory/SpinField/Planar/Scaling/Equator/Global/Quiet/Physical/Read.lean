module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Label
import Mathlib.Tactic.Linarith

/-! The original lattice reading at fixed slit width is the very
same four-term combination of half-plane probes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Price (Shape)

variable {F G : Set ℂ} {R r d L v : ℝ} {b : Prop}

theorem retained_eq (S : Finset Sweep.Site → ℝ)
    (g : Shape R r d b (F \ G) (F ∩ G) (G \ F)) (hv : v < d*r) (hL : 0 < L) :
    Curve.reading S L (retain (F ∩ G) v) (F \ G) (G \ F) =
      mutualCost S (magnify L (east F v)) (magnify L (west G v)) -
        mutualCost S (magnify L (east (F ∩ G) v)) (magnify L (west G v)) -
        mutualCost S (magnify L (east F v)) (magnify L (west (F ∩ G) v)) +
        mutualCost S (magnify L (east (F ∩ G) v)) (magnify L (west (F ∩ G) v)) := by
  have h₁ : east (F ∩ G) v ∪ (F \ G) = east F v := by
    ext z
    constructor
    · rintro (h|h)
      · exact ⟨h.1.1,h.2⟩
      exact ⟨h.1,hv.trans_le (g.start z h)⟩
    rintro ⟨h,h'⟩
    by_cases hz : z ∈ G
    · exact .inl ⟨⟨h,hz⟩,h'⟩
    exact .inr ⟨h,hz⟩
  have h₂ : west (F ∩ G) v ∪ (G \ F) = west G v := by
    ext z
    constructor
    · rintro (h|h)
      · exact ⟨h.1.2,h.2⟩
      exact ⟨h.1,(g.finish z h).trans_lt (neg_lt_neg hv)⟩
    rintro ⟨h,h'⟩
    by_cases hz : z ∈ F
    · exact .inl ⟨⟨hz,h⟩,h'⟩
    exact .inr ⟨h,hz⟩
  rw [read_eq S hL (retain_window g.base v) g.first g.last,
    retain,scale_union,Arm.Slot.four S ((east_window g.base v).magnify hL) (g.first.magnify hL)
      ((west_window g.base v).magnify hL) (g.last.magnify hL),
    ← scale_union,← scale_union,h₁,h₂]


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Sweep.Site → ℝ}
    {X Y : ℝ → Set ℂ} {κ e : ℝ} {N : ℕ → ℝ}

open scoped Topology

theorem ReadyAt.limit (hc : ReadyAt Ω M X Y e κ) (h : Curve.PairTransfer S N Ω M)
    (hN : ∀ n, 0 < N n) (hs : Submodular S) (hf : Nested X) (hg : Nested Y)
    (he : 0 < e) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (g : Shape R r d b (X κ \ Y κ) (X κ ∩ Y κ) (Y κ \ X κ)) (hv : e*κ < d*r) :
    Tendsto (fun n => Curve.reading S (N n) (retain (X κ ∩ Y κ) (e*κ))
      (X κ \ Y κ) (Y κ \ X κ)) atTop (𝓝 (measured Ω M (X κ) (Y κ) (e*κ))) := by
  have h₀ : Nested (X ⊓ Y) := hf.inter hg
  have h₁ := hc.1.limit h hN hs hf hg he hκ
  have h₂ := hc.2.1.limit h hN hs h₀ hg he hκ
  have h₃ := hc.2.2.1.limit h hN hs hf h₀ he hκ
  have h₄ := hc.2.2.2.1.limit h hN hs h₀ h₀ he hκ
  exact (((h₁.sub h₂).sub h₃).add h₄).congr fun n => (retained_eq S g hv (hN n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
