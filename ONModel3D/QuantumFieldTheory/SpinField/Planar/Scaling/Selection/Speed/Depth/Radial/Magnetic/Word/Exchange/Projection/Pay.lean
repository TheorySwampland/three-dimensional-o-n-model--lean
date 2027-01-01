module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transport the thin clipped data to their shared outer ring. Its two measured records can be exchanged at a cost independent of the number of other sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox ring thickness)
open Expense (Position StateSpace)
open Layout (budget outer inner)
open Wedge (tolerance Matches)
open scoped Classical Topology

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [Nonempty A]
    {m g j d t H k : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {p u x : Site}
    {P : Kernel (StateSpace A m j) I} {V : Kernel (StateSpace A m j) J}
    {Q : Model (StateSpace A m j)}
    {r s δ η M B E τ : ℝ}
local notation "S" => box (extentBox m j)
local notation "B₀" => budget m 1
local notation "R" => (t,ring u H)
local notation "O" => (Layout.outer m j d p : Set Site)
local notation "D" => (Layout.inner m j d p : Set Site)

namespace Nested
variable (h : Nested K j d p t H u P) (z : Position m j d p)
local notation "Y" => Entry.sample K R h.single.within
local notation "T" => z.read hc

set_option maxHeartbeats 1200000 in
theorem compare (ht : Transferable K B₀ j k s δ τ Q)
    (hw : StableLaw K B₀ j k s (tolerance k) τ Q)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1/2)
    (hM : 0 ≤ M) (he : τ*M ≤ E) (hb : B ≤ M) (hs : 0 ≤ s) (hr : s ≤ r)
    {f : I → Direction} {y : Entry.Output A R → Direction}
    {v : Expense.Report A m j d p → Direction}
    (hf : ∀ i, testNorm k s (f i) ≤ M) (hy : ∀ i, testNorm k s (y i) ≤ M)
    (hg : Matches Q Y k s y (source Q P f Y) E)
    (ha : Projection.Arm Q T O k r s M B η E (report P f) v) :
    Q.fare T k s (v-Q.predict T Y k s δ y) ≤ outerFee k * E :=
  Exchange.outer hM he hδ hd (h.charge Q) (z.charge hc Q) hg ha.own
    (ht h.self) (ht (h.test z hc)) (h.outer_accurate z hc ht)
    (h.stable z hw) (h.joined z hc hw) (Wedge.faithful z hc hw)
    hf hy (fun i => (ha.small hs hr i).trans hb)

end Nested

namespace Projection

def fee (k : ℕ) (B : ℝ) := 2*outerFee k + 506*B^5

omit [Nonempty A] in
theorem fares {f g a b : I → Direction}
    (h₁ : Q.fare P k s (a-f) ≤ outerFee k * E)
    (h₂ : Q.fare P k s (b-g) ≤ outerFee k * E)
    (h : Q.fare P k s (a-b) ≤ 506*B^5*E) :
    Q.fare P k s (f-g) ≤ fee k B*E := by
  have hh (i) : testNorm k s ((f-g) i) ≤ testNorm k s ((a-f) i) +
      testNorm k s ((a-b) i) + testNorm k s ((b-g) i) := by
    have he := (map_add_le_add (testNorm k s) ((a-b) i-(a-f) i) ((b-g) i)).trans
      (add_le_add (map_sub_le_add ..) le_rfl)
    simp only [Pi.sub_apply,sub_sub_sub_cancel_left,sub_add_sub_cancel] at he ⊢
    rwa [add_comm (testNorm _ _ (a i-b i))] at he
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh i)
    (Q.charge_nonneg P i)).trans ?_
  simp only [mul_add,sum_add_distrib]
  exact (add_le_add (add_le_add h₁ h) h₂).trans_eq (by unfold fee; ring)

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
