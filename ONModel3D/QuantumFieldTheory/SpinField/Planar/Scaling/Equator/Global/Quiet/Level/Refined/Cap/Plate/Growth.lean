module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Plate.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A singleton pair on a fixed mesh has polynomial information
growth under arbitrary exterior preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate

open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Refined.Blend (Growth fee)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x : H} {U : Motion H} {F : H → ℝ} {L : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι] {M : Finset ι → VonNeumannAlgebra H}
    {S N A B : Finset ι} {f : Finset ι → ℝ} {test : ι → ι → Prop} {C : ℝ}

open Set Metric
variable {W : Set ℂ → VonNeumannAlgebra H} {V E T : Set ℂ} {d κ a : ℝ}
    {D : ι → Set ℂ} {i j : Finset ι} {Z : Finset (Finset ι)}
    {l : Finset (Finset ι) → ℝ}

theorem geometry (h : Read.Dyadic.Detects W Ω) {N S T : Set ℂ} {c : ℂ}
    (g : Geometry N S T c d) (hd : 0 < d) (hl : W (ball c (2*d)) ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ Growth L Ω (W N) (W T) (W S) C 30 := by
  obtain ⟨f⟩ := g.across
  obtain ⟨b,⟨u⟩⟩ := Read.Cut.chart g.open_base f
  let β := min (1 / (1000*(1+u.cross.C))) (u.cross.margin/(1000*d))
  have hp := u.cross.pos
  have hm := u.cross.thin.1
  have hb : 0 < β := by unfold β; positivity
  have h₁ : 1000*β*(1+u.cross.C) ≤ 1 := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ)<1000*(1+u.cross.C))).mp
      (show β ≤ _ from min_le_left _ _)
    linarith only [he]
  have h₂ : 1000*β*d ≤ u.cross.margin := by
    have he := (le_div_iff₀ (by positivity : (0:ℝ)<1000*d)).mp
      (show β ≤ _ from min_le_right _ _)
    linarith only [he]
  obtain ⟨C,hC,hC'⟩ := h β hb f.points.card
  exact ⟨C * (1+|Real.log b|)^30,by positivity,fun s hs Y hy =>
    hC' N S T c d b g u h₁ h₂ c (2*d) (mul_pos two_pos hd) Subset.rfl s hs Y (anti hl hy)⟩

theorem growth [TopologicalSpace.SeparableSpace H] (h : Cell.Chart W V D)
    (ha : Circles (frontier V)) (hc : ∀ i, Circles (frontier (D i))) (he : Resolves V D E)
    (hd : 0 < d) (hf : Cell.Fine (tile V D) (d/4)) (u : Read.Dyadic.Detects W Ω)
    (hl : ∀ c ∈ E, W (ball c (2*d)) ≤ L)
    (ht : Cut (Cell.apart (tile V D) (3*d)) (· ⊆ index V D E) Z {i} {j}) :
    ∃ C : ℝ, 0 ≤ C ∧ Growth L Ω (algebra W V D Z) (algebra W V D {j}) (algebra W V D {i}) C 30 := by
  rcases (tile V D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have h₁ : algebra W V D {i} = algebra W V D ∅ := by
      rw [algebra,pack_single,hu,algebra]
      simp [Cell.pack]
    refine ⟨0,le_rfl,fun _ _ Y _ _ hx => ?_⟩
    rw [h₁,← h.partition.union,← observed,h.partition.empty hx ht.right]
    exact bot_le
  have hi : i ∈ index V D E := ht.valid (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr (Finset.mem_singleton_self i)))))
  obtain ⟨N,hn,hg⟩ := Transverse.geometry h ha hc hd hf (U := Z) (i := i) (j := j)
    ⟨trivial,ht.left,ht.right,fun _ h₁ _ h₂ => (ht.apart _ h₁ _ h₂).shrink hd⟩ hh
  have hm (k : Finset ι) : algebra W V D {k} = W (tile V D k) := by rw [algebra,pack_single]
  rw [hm,hm,← hn]
  exact geometry u hg hd (hl _ (he.piece hi hh))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Plate
end
