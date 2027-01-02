module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Faithful
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Terminal.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Change the registered terminal reports while retaining the entire attached old sample and every remaining raw mark. The additional labels have a uniform cardinality bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A ι E : Type} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype E] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {J : ι → Type} [∀ i, Fintype (J i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {V : ∀ i, Kernel (↥S → A) (J i)}
    {u : ∀ i, J i → Direction} {v : ∀ i, I i → Direction}
    {P : Kernel (↥S → A) E} {a : E → Direction}
    {W : Set Site} {Y : (↥S → A) → Direction}

open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
variable {α C : Type} [Fintype α] [Fintype C] {z : α → ↥S} {f : α → A → Direction}
    {m N B₀ j n b b' : ℕ} {K : Channel (width m) A}
    {Z : Kernel (↥S → A) C} {W' : Set Site}

variable {D F G H L R σ : ℝ} {X Y' : ι → (↥S → A) → Direction}
    {h : Entry.Ring} {d : ι → Set Site}

variable [Nonempty A]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5600 in
theorem transmit (hB : TreeJet.Layout.budget m N ≤ B₀) (hj : 25*width m ≤ j)
    (h : StableLaw K B₀ j k (Arm.test σ k j) δ (exp (-D*j)) Q)
    (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hn : Fintype.card ι ≤ n) (hn' : Fintype.card α ≤ n) (hJ : n ≤ j)
    (hm : High k b (2*(G+n*R)) (n*H) L)
    (hr : Reconcile.Bundle.Permits n j H (2+2*(G+n*R)) D)
    (hq : Q.price (Kernel.reveal id) k 4 ≤ exp (L*j)^4)
    (o : ∀ i, Observation K N j k Q D H (d i) (X i) (Y' i))
    (hd : Pairwise fun i l => Disjoint (d i) (d l))
    (hp : Entry.Bundle K j (j*Entry.cost N j) W P)
    (hw : Disjoint W (⋃ i, d i))
    (hz : ∀ a, (z a).val ∈ (⋃ i, d i)ᶜ)
    (ha : (∑ t, Q.charge P t * testNorm k 1 (a t)^b) ≤ exp (G*j)^b)
    (hR : 0 ≤ R) (hf : ∀ i y, testNorm k 1 (f i y) ≤ exp (R*j)) :
    let X₀ := ∏ i, (fun x : ↥S → A => f i (x (z i)))
    testNorm k 1 (Q.law ((report P a * ∏ i, X i) * X₀) -
      Q.law ((report P a * ∏ i, Y' i) * X₀)) ≤ exp (-(j:ℝ)) := by
  intro X₀
  have h₀ := faithful hB hj h hp ((family o hd).bundle
    (Nat.mul_le_mul_right _ (hn.trans hJ))) hw (hn'.trans hJ) z
  have hl : Located P (⋃ i, d i)ᶜ :=
    fun _ _ he => hp.reads fun i hi => he i (Set.disjoint_left.mp hw hi)
  have hd' (i) : Disjoint (d i) (⋃ i, d i)ᶜ := by
    exact Set.disjoint_left.mpr fun _ hi hn => hn (Set.mem_iUnion.mpr ⟨i,hi⟩)
  have he := restore (show 2 ≤ j by have := width_pos m; omega) hH hσ hσ' hδ hδ' hn hr hm hq h₀
    hd hd' (localize hl hz) (enlarged z hR hn' hf ha) (fun i => (o i).law)
  have hm₀ : report (P.join (bare z)) (both a f) = report P a * X₀ := value ..
  rw [hm₀,prod_congr rfl (fun i _ => (o i).actual),prod_congr rfl (fun i _ => (o i).old),
    mul_right_comm (report P a) X₀,mul_right_comm (report P a) X₀,← neg_sub,
    map_neg_eq_map] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Terminal
end
