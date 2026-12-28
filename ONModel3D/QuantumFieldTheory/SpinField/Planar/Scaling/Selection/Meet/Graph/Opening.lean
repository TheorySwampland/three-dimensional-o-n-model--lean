module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Description
import Mathlib.Tactic.Positivity

/-! Assemble the counted cuts from magnetic words and the signed
template entries used to construct each inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open Real

variable {ι E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter ι} {y : ι → E} {a : ι → ℝ} {Z : ι → T}
    {p : ι → FormalMultilinearSeries ℝ E T} {U : ι → T →L[ℝ] T}
    {S : ι → Assembly T} {K L H c : ℝ} {D : ℕ}

/-- Opening the cuts at one common depth multiple. The only inputs
involving the two laws are the word estimates and fixed template
identities on the selected factors. -/
structure Opening (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (U : ι → T →L[ℝ] T) (p : ι → FormalMultilinearSeries ℝ E T)
    (S : ι → Assembly T) (K L H c : ℝ) (D : ℕ) : Prop where
  homogeneous : ∀ i, ∀ᶠ s in l, term p i y s = (S s).collect ((S s).coefficient i)
  target : ∀ᶠ s in l, U s (Z s) = (S s).target
  count : ∀ᶠ s in l, Count (S s) K (L * window a s)
  factor : ∃ (n : ℕ) (tag : Place S → Fin n), ∀ i,
    Description ((comap Place.time l) ⊓ principal {v | tag v = i})
      (fun v => a v.time) Place.value H c D

theorem Opening.opened (h : Opening l y a Z U p S K L H c D) (ha : PositiveScale l a)
    (hk : 1 ≤ K) (hl : 0 ≤ L) :
    Opened l y a Z U p S ((1+log (3*K))*L) (H+1+1) c D := by
  refine ⟨h.homogeneous, h.target, ?_, ?_⟩
  · filter_upwards [ha.large, h.count] with s hs he
    rw [mul_assoc]
    exact he.bounded hk (mul_nonneg hl (zero_le_one.trans hs))
  obtain ⟨n,tag,he⟩ := h.factor
  exact transfer_of_finite (positive ha S) tag he

/-- All constants paid prior to choosing the depth are uniform over
the subsequently selected graph positions and final Taylor orders. -/
def Decomposition (l : Filter ι) (y : ι → E) (a : ι → ℝ) (Z : ι → T)
    (cut : ℕ → ι → T →L[ℝ] T) (layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T) : Prop :=
  ∀ B, ∃ K L H c : ℝ, 1 ≤ K ∧ 0 ≤ L ∧ 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ S,
    Opening l y a Z (cut B) (layer B D) S K L H c D

variable {cut : ℕ → ι → T →L[ℝ] T}
    {layer : ℕ → ℕ → ι → FormalMultilinearSeries ℝ E T}

theorem Decomposition.opened (h : Decomposition l y a Z cut layer) (ha : PositiveScale l a) :
    ∀ B, ∃ L H c : ℝ, 0 ≤ H ∧ 0 < c ∧ ∀ᶠ D in atTop, ∃ S,
      Opened l y a Z (cut B) (layer B D) S L H c D := by
  intro B
  obtain ⟨K,L,H,c,hk,hl,hh,hc,hd⟩ := h B
  refine ⟨(1+log (3*K))*L, H+1+1, c, by positivity, hc, ?_⟩
  filter_upwards [hd] with D hD
  obtain ⟨S, hs⟩ := hD
  exact ⟨S, hs.opened ha hk hl⟩

theorem Decomposition.prediction (h : Decomposition l y a Z cut layer) (ha : PositiveScale l a) :
    Prediction l y a Z cut layer :=
  of_slots ha (h.opened ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
