module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Common.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use a single bounded output to compare infinite columns. The two approximation errors are measured in their respective true laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Reverse (normAt)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}
    {F G : Layers A} {f g : Word A s → ℝ}

open Actual.Whitney.Dual (gate gate_cost)
open Potential.Change (norm_sub tail)

theorem expose (hk : 0 < k) {h : s ≤ N}
    (hf : NormLE p k ε (summed p F - (Hilbert.tests p).expand (box s) f))
    {X : Word A N → ℝ}
    (hx : Moment (table p hp (box N)) k ε (X - f ∘ extract h)) :
    NormLE p k (ε+ε) (summed p F - (Hilbert.tests p).expand (box N) X) := by
  have ht := hx.expand hk
  rw [← (Hilbert.tests p).expand_sub] at ht
  rw [(Hilbert.tests p).expand_refine (box_subset h)] at hf
  exact hf.chain ht.reverse hk

theorem on_gate (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hk : 0 < k) (X Y : Word A N → ℝ)
    (he : NormLE p k D ((Hilbert.tests p).expand (box N) X -
      (Hilbert.tests p).expand (box N) Y)) :
    NormLE q k (2*D) ((Hilbert.tests q).expand (box N) (gate p q N X) -
      (Hilbert.tests q).expand (box N) (gate p q N Y)) := by
  rw [(Hilbert.tests p).expand_sub] at he
  refine norm_sub ?_
  rw [← map_sub]
  exact (gate_cost hp hq hk _).trans (mul_le_mul_of_nonneg_left he.2 zero_le_two)

set_option maxHeartbeats 650000 in
theorem point (hk : 2 ≤ k) (hδ : 0 < δ) {h : s ≤ N}
    (hf : NormLE p k ε (summed p F - (Hilbert.tests p).expand (box s) f))
    (hg : NormLE q k ε (summed q G - (Hilbert.tests q).expand (box s) g))
    (hF : Decays p k δ D F)
    (hm : Common.Holds hp hq h k C ε f g)
    (hD : 2*D*exp (-(δ*N)) ≤ ε)
    (h₁ : normAt q k (gate p q N (partialWord F N) - partialWord (sharpen p q F) N) ≤ ε)
    (h₂ : ∀ X : Word A N → ℝ, (∀ x, |X x| ≤ C) → normAt q k (gate p q N X - X) ≤ ε) :
    NormLE q k (14*ε) (summed q (sharpen p q F) - summed q G) := by
  have hi : 0 < k := by omega
  obtain ⟨X,hX,hp',hq'⟩ := hm
  have he := expose hi hf hp'
  have hv := expose hi hg hq'
  have hl := tail hδ hk hF ((mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left hF.nonneg one_le_two) (Real.exp_pos _).le).trans hD)
  have hu := tail hδ hk (sharpen_decays hp hq hi hF) hD
  have ht := on_gate hp hq hi _ _ (hl.reverse.chain he hi)
  have hc' := (hu.chain (norm_sub h₁).reverse hi).chain ht hi
  exact ((hc'.chain (norm_sub (h₂ X hX)) hi).chain hv.reverse hi).mono
    (by linarith only [hp'.nonneg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
