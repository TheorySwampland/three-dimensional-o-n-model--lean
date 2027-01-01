module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Measure

/-! Pass to the omitted coordinates at the order of moments used by the signed reading. -/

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

variable {U : X → Direction} {T : Y → Direction} {D I : ℝ} {r : ℕ}

theorem Measures.exterior (hd : d ≤ k) (ht : Measures q k r H T)
    {G F : Y → Direction}
    (hf : |coeff d (reading q T (centeredTest q c V G))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V F))| ≤ B)
    (he : BoundedJet q k r E (fun x =>
      conditional q.mass c V G x - conditional q.mass c V F x)) :
    |coeff d (reading q T G) - coeff d (reading q T F)| ≤ A + H*E + B := by
  unfold centeredTest at hf hg
  rw [reading_sub,map_sub] at hf hg
  have hmid := ht.change hd he
  rw [abs_sub_comm] at hg
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hf hmid)) hg)

theorem signed_pass (hr : 0 < r) (hd : d ≤ k) (h : Independent K c f) (hu : ∀ y, |f y| ≤ 1)
    (hq : ∀ g, (attach p K).mean (g ∘ Prod.snd) = q.mean g)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V y) = 1)
    (hl : ∀ z w : X × Y, c z.2 = c w.2 → L z = L w)
    (hD : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k r D M N P)
    (hi : BoundedJet p k (2*(2*(2*(2*r)))) I g) (ht : Measures q k r H T)
    (hf : |coeff d (reading q T (centeredTest q c V (coarse p K W g f)))| ≤ A)
    (hg : |coeff d (reading q T (centeredTest q c V (reverseStep p K W (fine K g f))))| ≤ B)
    (he : |coeff d (reading p U (fine K g f)) -
      coeff d (reading q T (reverseStep p K W (fine K g f)))| ≤ E) :
    |coeff d (reading p U (fine K g f)) - coeff d (reading q T (coarse p K W g f))| ≤
      E + (A + H*(payment D M N P I + payment D M N P I) + B) := by
  have hi' := (bounded_pull (A := I) (p := attach p K) (q := p) (a := Prod.fst)
    (input_pull p K) (by omega : 0 < 2*(2*(2*(2*r)))) k g).mpr hi
  have h₁ := hD.charge hr (multiply (X := X × Y) (p := attach p K) (k := k)
    (j := 2*(2*(2*(2*r)))) (g := g ∘ Prod.fst) (B := I) hi'
    (f := fun z => f z.2) (fun z => hu z.2))
  have h₂ := hD.charge hr (multiply (X := X × Y) (p := attach p K) (k := k)
    (j := 2*(2*(2*(2*r)))) (g := g ∘ Prod.fst) (B := I) hi'
    (f := fun z => (K z.1).mean f) (fun z => (K z.1).abs_mean_bound hu))
  have h₃ : BoundedJet q k r (payment D M N P I + payment D M N P I)
      (fun y => conditional q.mass c V (coarse p K W g f) y -
        conditional q.mass c V (reverseStep p K W (fine K g f)) y) := by
    apply (bounded_pull hq hr k _).mp
    rw [gap p K g h hq hw hv hl]
    exact h₁.minus h₂ hr
  have ho := ht.exterior hd hf hg h₃
  rw [abs_sub_comm] at ho
  exact (abs_sub_le _ _ _).trans (add_le_add he ho)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
