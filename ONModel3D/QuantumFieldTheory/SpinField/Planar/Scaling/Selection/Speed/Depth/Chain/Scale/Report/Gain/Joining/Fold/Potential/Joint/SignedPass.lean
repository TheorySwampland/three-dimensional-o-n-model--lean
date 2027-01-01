module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Transfer

/-! Apply the exterior estimate to signed readings of two clipped tests, leaving a single explicit payment for the whole transfer. -/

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


open Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (Clip crop)

variable {Λ : Type} [Fintype Λ] [MeasurableSpace Λ] [MeasurableSingletonClass Λ]
    {z : Letters Λ} {n R t r : ℕ}
    {V₁ T : Word Λ R → Direction} {c₁ : Word Λ R → Z} {U : X → Direction}
    {f₁ : Word Λ R → ℝ} {K₁ : X → Law (Word Λ R)} {L₁ : X × Word Λ R → Direction}
    {G J I D D₀ D₁ : ℝ}

theorem signed_inverse (h₀ : 0 < r) (hp : ∀ f, (attach p K).mean (f ∘ Prod.snd) = q.mean f)
    (hr : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k r D M N P) :
    BoundedJet q k (2*r) P (fun x => (project univ q.mass c V x)⁻¹) := by
  apply (bounded_pull hp (by omega : 0 < 2*r) k _).mp
  have he := hr.output
  simp only [project_pull hp] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem signed_transfer (h₀ : 0 < r) (hz : ∀ S x, 0 < entries z S x) (hd : d ≤ k) (ht : 0 < t)
    (h : Independent K₁ c₁ f₁) (hu : ∀ y, |f₁ y| ≤ 1)
    (hq : ∀ f, (attach p K₁).mean (f ∘ Prod.snd) = (table z hz (box R)).mean f)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V₁ y) = 1)
    (hl : ∀ z w : X × Word Λ R, c₁ z.2 = c₁ w.2 → L₁ z = L₁ w)
    (hD : Residual (attach p K₁) Prod.snd (c₁ ∘ Prod.snd) (W ∘ Prod.fst)
      (V₁ ∘ Prod.snd) L₁ k r D M N P)
    (hi : BoundedJet p k (2*(2*(2*(2*r)))) I g) (hT : Measures (table z hz (box R)) k r H T)
    (hV : BoundedJet (table z hz (box R)) k (2*(2*r)) G V₁)
    {hn : n ≤ R}
    (hc : Clip z k (max (2*(2*r)) t) D₀ E hn (coarse p K₁ W g f₁))
    (hf : Clip z k (max (2*(2*r)) t) D₀ E hn (reverseStep p K₁ W (fine K₁ g f₁)))
    (hs : ∀ F, BoundedJet (table z hz (box n)) k t (((k:ℝ)+1)*D₀) F →
      |coeff d (reading (table z hz (box R)) T
        (centeredTest (table z hz (box R)) c₁ V₁ (crop hn F)))| ≤ J)
    (hr : |coeff d (reading p U (fine K₁ g f₁)) -
      coeff d (reading (table z hz (box R)) T (reverseStep p K₁ W (fine K₁ g f₁)))| ≤ D₁) :
    |coeff d (reading p U (fine K₁ g f₁)) -
      coeff d (reading (table z hz (box R)) T (coarse p K₁ W g f₁))| ≤
      fee k I G J D M N P H E D₁ := by
  have he := signed_inverse p K₁ h₀ hq hD
  have ha := signed_clip hz hd h₀ ht hV he hT hc hs
  have hb := signed_clip hz hd h₀ ht hV he hT hf hs
  exact signed_pass p K₁ g h₀ hd h hu hq hw hv hl hD hi hT ha hb hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
