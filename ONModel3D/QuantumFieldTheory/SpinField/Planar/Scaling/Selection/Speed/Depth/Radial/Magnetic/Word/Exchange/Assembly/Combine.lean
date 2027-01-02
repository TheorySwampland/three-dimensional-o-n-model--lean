module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Rings
import Mathlib.Tactic.Positivity

/-! Match the two ordered products by the given equivalence. All the fine-to-coarse costs on the common reports are summed at a single test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real TreeJet WordJet PowerSeries Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox axis Index)
open Expense (StateSpace Position pointKernel)
open Entry (sample Output)
open Layout (diameter)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j B k : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ρ R : Spacing} {α : ℝ} {a a' : Signal.Mark}
    {w w' : List Signal.Mark}
    {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}

local notation "J" => (j+1)
local notation "S" => box (extentBox m J)
local notation "W" => marks b t j u
local notation "W'" => marks b t J u

variable {e : Index w ≃ Index w'} {Q : Model (StateSpace A m (j+1))} {r δ τ : ℝ}
local notation "Y" => Entry.thin m g j
local notation "Y'" => Entry.thin m g J
local notation "B₀" => Layout.budget m 1

def Alignment.Fare (z : Alignment K g j ρ a a') (hc : Meet.Mixing.Interior K)
    (Q : Model (StateSpace A m J)) (k : ℕ) (r δ ε : ℝ)
    (f : Output A (Y' a') → Direction) (v : Output A (Y a) → Direction) :=
  Q.fare (z.outer hc) k r (Q.predict (z.outer hc) z.young k r δ f -
    Q.predict (z.outer hc) z.old k r δ v) ≤ ε

variable [Nonempty A] {H ε : ℝ}

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 5200 in
set_option synthInstance.maxSize 1024 in
theorem Arrangement.common (h : Arrangement K g j ρ w w' e)
    (hc : Meet.Mixing.Interior K) (hr : Expense.Record K g j w)
    (hs : StableLaw K B₀ J k r δ τ Q) (ht : Transferable K B₀ J k r δ τ Q)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hτ : 0 ≤ τ) (he : τ ≤ ε) (hH : 1 ≤ H)
    (f : ∀ i : Index w', Output A (Y' (w'.get i)) → Direction)
    (v : ∀ i : Index w, Output A (Y (w.get i)) → Direction)
    (hf : ∀ i o, testNorm k r (f i o) ≤ 2*H)
    (hv : ∀ i o, testNorm k r (v i o) ≤ 2*H)
    (hp : ∀ i, (h.point i).Fare hc Q k r δ ε (f (e i)) (v i)) :
    testNorm k r (Q.law (∏ i, report (h.point i).young (f (e i))) -
      Q.law (∏ i, report (h.point i).old (v i))) ≤
      ε*(18*H)^(Fintype.card (Index w)+1)+ε*(18*H)^(Fintype.card (Index w)+1) := by
  have hp₁ (i : Index w) := (h.point i).raised.fine.through (h.point i).raised.place hc ht
  have hp₂ (i : Index w) := (h.point i).raised.coarse.through (h.point i).raised.place hc ht
  have hj := hs (P := (h.family hc).read) Position.budget_le (h.sensed hc hr)
  exact product (A := A) («S» := S) (ι := Index w) (Q := Q) (k := k)
    (r := r) (δ := δ) (τ := τ) (ε := ε) (H := H)
    (I := fun i => Expense.Report A m J (diameter ρ (w'.get (e i))) (w'.get (e i)).1)
    («J» := fun i => Output A (Y' (w'.get (e i))))
    (O := fun i => Output A (Y (w.get i)))
    (U := fun i => region m J ρ (w'.get (e i)))
    (P := fun i => (h.point i).young) (V := fun i => (h.point i).old)
    (T := fun i => (h.point i).outer hc)
    hp₁ hp₂ hj hd hu hτ he hH
    (fun i => f (e i)) v (fun i => hf (e i)) hv h.separate hp

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5200 in
theorem Arrangement.combine (h : Arrangement K g j ρ w w' e)
    (hc : Meet.Mixing.Interior K) (hr : Expense.Record K g j w)
    (hs : StableLaw K B₀ J k r δ τ Q) (ht : Transferable K B₀ J k r δ τ Q)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hτ : 0 ≤ τ) (he : τ ≤ ε) (hH : 1 ≤ H)
    (hy : ∀ i : Index w', Entry.support K (Y' (w'.get i)) ⊆ S)
    (f : ∀ i : Index w', Output A (Y' (w'.get i)) → Direction)
    (v : ∀ i : Index w, Output A (Y (w.get i)) → Direction)
    (hf : ∀ i o, testNorm k r (f i o) ≤ 2*H)
    (hv : ∀ i o, testNorm k r (v i o) ≤ 2*H)
    (hp : ∀ i, (h.point i).Fare hc Q k r δ ε (f (e i)) (v i)) :
    testNorm k r (Q.law (∏ i, report (h.point i).old (v i)) -
      Q.law (∏ i, report (sample K (Y' (w'.get i)) (hy i)) (f i))) ≤
      ε*(18*H)^(w.length+1)+ε*(18*H)^(w.length+1) := by
  have hq := h.common hc hr hs ht hd hu hτ he hH f v hf hv hp
  have h₁ : (∏ i, report (h.point i).young (f (e i))) =
      ∏ i, report (sample K (Y' (w'.get i)) (hy i)) (f i) :=
    Fintype.prod_equiv e _ _ fun _ => rfl
  rw [h₁,show Fintype.card (Index w) = w.length from Fintype.card_fin _] at hq
  rw [← neg_sub,map_neg_eq_map]
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
