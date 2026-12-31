module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Dyadic.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Detect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finiteness on a fixed belt. For the prepared vector only the
small disk centered at the measured cell needs to commute with the
preparation. The conditioning region can be arbitrarily large. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (tile index Resolves algebra pack)
open Refined.Transverse (Circles Geometry pack_single)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
    {V E T : Set ℂ} {D : ι → Set ℂ} {d : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {Y : H →L[ℂ] H}

def Atoms (M : Set ℂ → VonNeumannAlgebra H) (x : H) (E : Set ℂ) (d : ℝ) : Prop :=
  ∀ c ∈ E, ∀ N S T, Geometry N S T c d → chargeAt x (M N) (join (M N) (M T)) (M S) ≠ ⊤

theorem detected (h : Reading.Detects M x) (E : Set ℂ) (hd : 0 < d) : Atoms M x E d :=
  fun _ _ _ _ _ => h hd _ _ _ _

theorem prepared (h : Read.Dyadic.Detects M Ω) (hd : 0 < d)
    (hy : ∀ c ∈ E, Y ∈ (M (ball c (2*d))).commutant) (hn : ‖Y Ω‖ = 1) :
    Atoms M (Y Ω) E d := by
  intro c hc N S T g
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
  obtain ⟨C,_,hC⟩ := h β hb f.points.card
  have hk : 1 ≤ ‖Y‖+1 := le_add_of_nonneg_left (norm_nonneg _)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hC N S T c d b g u h₁ h₂ c (2*d) (mul_pos two_pos hd) Subset.rfl _ hk Y (hy c hc)
      (by linarith only [Real.add_one_le_exp (‖Y‖+1)]) hn)

theorem finite (h : Cell.Chart M V D) (ha : Circles (frontier V))
    (hc : ∀ i, Circles (frontier (D i))) (he : Resolves V D E)
    (hd : 0 < d) (hf : Cell.Fine (tile V D) (d/4)) (hx : ‖x‖ = 1) (u : Atoms M x E d) :
    Valuation.Finite (Cell.apart (tile V D) d) (· ⊆ index V D E) (algebra M V D) x := by
  refine ⟨fun hs ht => ht.trans hs,?_⟩
  intro U i j ht
  rcases (tile V D i).eq_empty_or_nonempty with hu|⟨c,hh⟩
  · have hl : algebra M V D {i} = algebra M V D ∅ := by
      rw [algebra,pack_single,hu,algebra]
      simp [pack]
    rw [Valuation.observed,hl,← Valuation.observed,h.partition.empty hx ht.right]
    exact ENNReal.zero_ne_top
  have hi : i ∈ index V D E := ht.valid (Finset.mem_union.mpr
    (.inl (Finset.mem_union.mpr (.inr (Finset.mem_singleton_self i)))))
  obtain ⟨N,hn,hg⟩ := Transverse.geometry h ha hc hd hf
    (U := U) (i := i) (j := j) ⟨trivial,ht.left,ht.right,ht.apart⟩ hh
  rw [Valuation.observed,h.partition.union,← hn]
  have hm (l : Finset ι) : algebra M V D {l} = M (tile V D l) := by rw [algebra,pack_single]
  rw [hm,hm]
  exact u c (he.piece hi hh) N _ _ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
