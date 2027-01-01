module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Step

/-! A mixed reading passes to the coarse table with a single posterior on the omitted block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)

variable {X Y Z : Type} [Fintype X] [Fintype Y] (p : Law X) (K : X → Law Y)
    {k d : ℕ} {q : Law Y} {c : Y → Z}
    {W : X → Direction} {V : Y → Direction} {L : X × Y → Direction}
    {f : Y → ℝ} {A B E H M N P : ℝ} (g : X → Direction)

set_option maxHeartbeats 700000


variable {U : X → Direction} {T : Y → Direction} {D I : ℝ}

theorem pass (hd : d ≤ k) (h : Independent K c f)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (h₁ : BoundedJet (attach p K) k 2 M (liftedCost p K c W V L (product g f)))
    (h₂ : BoundedJet (attach p K) k 2 N
      (liftedCost p K c W V L (fine K g f ∘ Prod.fst)))
    (ht : BoundedJet q k 2 P T)
    (hf : |coeff d (reading q T (centeredTest q c V (coarse p K W g f)))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V (reverseStep p K W (fine K g f))))| ≤ B)
    (hr : |coeff d (reading p U (fine K g f)) -
      coeff d (reading q T (reverseStep p K W (fine K g f)))| ≤ E) :
    |coeff d (reading p U (fine K g f)) - coeff d (reading q T (coarse p K W g f))| ≤
      E + (A + P*(M+N) + B) := by
  have he : BoundedJet q k 2 (M+N) (fun y => conditional q.mass c V (coarse p K W g f) y -
      conditional q.mass c V (reverseStep p K W (fine K g f)) y) := by
    apply (bounded_pull hq (by decide : 0 < 2) _ _).mp
    rw [gap p K g h hq hw hv hl]
    exact h₁.minus h₂ (by decide)
  have ho := via_exterior hd ht hf hg he
  rw [abs_sub_comm] at ho
  exact (abs_sub_le _ _ _).trans (add_le_add hr ho)

theorem input (hi : BoundedJet p k 32 I g) : BoundedJet (attach p K) k 32 I (g ∘ Prod.fst) :=
  (bounded_pull (A := I) (p := attach p K) (q := p) (a := Prod.fst)
    (input_pull p K) (by decide : 0 < 32) k g).mpr hi

theorem direct (hu : ∀ y, |f y| ≤ 1) (hi : BoundedJet p k 32 I g) :
    BoundedJet (attach p K) k 32 I (product g f) :=
  multiply (X := X × Y) (p := attach p K) (k := k) (j := 32) (g := g ∘ Prod.fst) (B := I) (input p K g hi) (f := fun z => f z.2) (fun z => hu z.2)

theorem output (hu : ∀ y, |f y| ≤ 1) (hi : BoundedJet p k 32 I g) :
    BoundedJet (attach p K) k 32 I (fine K g f ∘ Prod.fst) :=
  multiply (X := X × Y) (p := attach p K) (k := k) (j := 32) (g := g ∘ Prod.fst) (B := I) (input p K g hi) (f := fun z => (K z.1).mean f) (fun z => (K z.1).abs_mean_bound hu)

theorem charge (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k 2 D M N P) {G : X × Y → Direction}
    (h : BoundedJet (attach p K) k 32 I G) :
    BoundedJet (attach p K) k 2 (payment D M N P I) (liftedCost p K c W V L G) :=
  hD.charge (by decide) h

theorem priced (hd : d ≤ k) (h : Independent K c f) (hu : ∀ y, |f y| ≤ 1)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k 2 D M N P)
    (hi : BoundedJet p k 32 I g) (ht : BoundedJet q k 2 H T)
    (hf : |coeff d (reading q T (centeredTest q c V (coarse p K W g f)))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V (reverseStep p K W (fine K g f))))| ≤ B)
    (hr : |coeff d (reading p U (fine K g f)) -
      coeff d (reading q T (reverseStep p K W (fine K g f)))| ≤ E) :
    |coeff d (reading p U (fine K g f)) - coeff d (reading q T (coarse p K W g f))| ≤
      E + (A + H*(payment D M N P I + payment D M N P I) + B) := by
  exact pass p K g hd h hq hw hv hl
    (charge p K hD (direct p K g hu hi)) (charge p K hD (output p K g hu hi)) ht hf hg hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
