module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Tail.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single choice of grid handles both clipped regions and the two local complements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real
open Refined.Cell (envelope chartRadius)
open Refined.Dyadic (Original Spaced step)
open scoped Topology Classical

variable {C R h s κ t B γ : ℝ} {p : ℂ} {n j k : ℕ} {U A E F : Set ℂ}
    {K J : Finset (ℂ × ℝ)} {i : ℂ × ℝ}

open Refined.Section (charge Bound)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}

def Test (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (n : ℕ) (C B γ s : ℝ) :=
  ∀ U A B' : Set ℂ, Dyadic.Small (n+38) s (C+12) U A B' →
    |Section.charge M x Ω U A B'| ≤ Dyadic.cost B γ s

theorem Good.applies (w : Window C h R p κ) (g : Good K (n+2) (C+12) R)
    (hc : Test M x Ω n C B γ s) (hs : 0 < s) (hl : s ≤ R)
    (ho : Original (envelope κ) E K) (hd : Spaced K s) :
    Bound M x Ω (envelope κ) E (2*s) s (Dyadic.cost B γ s) := by
  intro U A D hf
  have h₁ := Dyadic.small ho w.ratio hd hs (hl.trans (w.size.2.trans (by norm_num)))
    (by linarith only [w.one] : 12 ≤ C+12) g.bounds hf
  obtain ⟨J,hJ⟩ := h₁.circles
  have h₂ : J.card ≤ n+38 := by have := g.count; have := hJ.count; omega
  exact hc U A D ⟨h₁.open₀,h₁.open₁,h₁.open₂,h₁.inside,h₁.left,h₁.right,
    h₁.far,h₁.size,J,h₂,hJ.centers,hJ.inner,hJ.gap,hJ.covers⟩

theorem Window.choose (w : Window C h R p κ) (hF : Rim n C h F) (hE : Rim n C h E)
    (hc : ∀ s ∈ Ioc 0 R, Test M x Ω n C B γ s)
    (hR : ((n:ℝ)+2+(n+2))*(C+12+2)*64*R^2 < 1/100)
    {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) :
    ∃ (t : ℝ) (k : ℕ), t ∈ Ioo (1:ℝ) 2 ∧ P t ∧
      18*step t k ≤ R ∧ R ≤ 19*step t k ∧
      ∀ j ≥ k, decay M x Ω κ B γ (ball p R) F E (step t j) := by
  obtain ⟨I,g,i,i'⟩ := w.original hF
  obtain ⟨J,h,j,j'⟩ := w.original hE
  have hp := w.one
  have ha : ((I ∪ J).card:ℝ) ≤ (n:ℝ)+2+(n+2) := by
    exact_mod_cast (Finset.card_union_le I J).trans (Nat.add_le_add g.count h.count)
  have hb (i : ℂ × ℝ) (hi : i ∈ I ∪ J) : 0 < i.2 ∧ i.2 ≤ C+12 := by
    have hf := pow_pos w.size.1 4
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ⟨hf.trans_le (g.clear.1 i hi),(g.bounds i hi).2⟩
    exact ⟨hf.trans_le (h.clear.1 i hi),(h.bounds i hi).2⟩
  have h₀ := (mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (C+12+2)*64*R^2 by have hC := zero_lt_one.trans_le hp; positivity))
  obtain ⟨t,k,ht,ht',hu,hv,hs⟩ := Bridge.choose w.size.1 (w.size.2.trans (by norm_num))
    (by linarith only [hp] : 0 ≤ C+12) hb (by linarith only [h₀,hR]) hP
  refine ⟨t,k,ht,ht',hu,hv,?_⟩
  have hpos := zero_lt_one.trans ht.1
  have hh : step t k ≤ R := by linarith only [hu,Dyadic.pos hpos k]
  intro m hm
  have hi := Bridge.spacing g.clear Finset.subset_union_left hpos hh hs hm
  have hj := Bridge.spacing h.clear Finset.subset_union_right hpos hh hs hm
  have huv := (Bridge.decreasing hpos hm).trans hh
  have h₁ := Dyadic.pos hpos m
  have hs' := hc _ ⟨h₁,huv⟩
  exact ⟨g.applies w hs' h₁ huv i hi,h.applies w hs' h₁ huv j hj,
    g.applies w hs' h₁ huv i' hi,h.applies w hs' h₁ huv j' hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
