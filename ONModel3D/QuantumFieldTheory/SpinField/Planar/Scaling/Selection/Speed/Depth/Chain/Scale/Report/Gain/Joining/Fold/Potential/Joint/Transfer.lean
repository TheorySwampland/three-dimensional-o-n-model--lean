module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Pass

/-! Apply the exterior estimate to the two clipped tests, leaving a single explicit payment for the whole transfer. -/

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
    {z : Letters Λ} {n R t : ℕ}
    {V₁ T : Word Λ R → Direction} {c₁ : Word Λ R → Z} {U : X → Direction}
    {f₁ : Word Λ R → ℝ} {K₁ : X → Law (Word Λ R)} {L₁ : X × Word Λ R → Direction}
    {G J I D D₀ D₁ : ℝ}

def cutFee (k : ℕ) (H G P E J : ℝ) := H*(((k:ℝ)+1)*E+G*(((k:ℝ)+1)*E)*P)+J

def fee (k : ℕ) (I G J D M N P H E D₁ : ℝ) :=
  D₁ + (cutFee k H G P E J + H*(payment D M N P I + payment D M N P I) + cutFee k H G P E J)

theorem output_inverse (hp : ∀ f, (attach p K).mean (f ∘ Prod.snd) = q.mean f)
    (hr : Residual (attach p K) Prod.snd (c ∘ Prod.snd) (W ∘ Prod.fst)
      (V ∘ Prod.snd) L k 2 D M N P) :
    BoundedJet q k 4 P (fun x => (project univ q.mass c V x)⁻¹) := by
  apply (bounded_pull hp (by decide : 0 < 4) k _).mp
  have he := hr.output
  simp only [project_pull hp] at he
  exact he

set_option maxHeartbeats 1200000 in
theorem transfer (hz : ∀ S x, 0 < entries z S x) (hd : d ≤ k) (ht : 0 < t)
    (h : Independent K₁ c₁ f₁) (hu : ∀ y, |f₁ y| ≤ 1)
    (hq : ∀ f, (attach p K₁).mean (f ∘ Prod.snd) = (table z hz (box R)).mean f)
    (hw : ∀ x, constantCoeff (W x) = 1) (hv : ∀ y, constantCoeff (V₁ y) = 1)
    (hl : ∀ z w : X × Word Λ R, c₁ z.2 = c₁ w.2 → L₁ z = L₁ w)
    (hD : Residual (attach p K₁) Prod.snd (c₁ ∘ Prod.snd) (W ∘ Prod.fst)
      (V₁ ∘ Prod.snd) L₁ k 2 D M N P)
    (hi : BoundedJet p k 32 I g) (hT : BoundedJet (table z hz (box R)) k 2 H T)
    (hV : BoundedJet (table z hz (box R)) k 8 G V₁)
    {hn : n ≤ R}
    (hc : Clip z k (max 8 t) D₀ E hn (coarse p K₁ W g f₁))
    (hf : Clip z k (max 8 t) D₀ E hn (reverseStep p K₁ W (fine K₁ g f₁)))
    (hs : ∀ F, BoundedJet (table z hz (box n)) k t (((k:ℝ)+1)*D₀) F →
      |coeff d (reading (table z hz (box R)) T
        (centeredTest (table z hz (box R)) c₁ V₁ (crop hn F)))| ≤ J)
    (hr : |coeff d (reading p U (fine K₁ g f₁)) -
      coeff d (reading (table z hz (box R)) T (reverseStep p K₁ W (fine K₁ g f₁)))| ≤ D₁) :
    |coeff d (reading p U (fine K₁ g f₁)) -
      coeff d (reading (table z hz (box R)) T (coarse p K₁ W g f₁))| ≤
      fee k I G J D M N P H E D₁ := by
  have he := output_inverse p K₁ hq hD
  have ha := centered_clip hz hd (by decide : 8 ≤ 8) ht hV he hT hc hs
  have hb := centered_clip hz hd (by decide : 8 ≤ 8) ht hV he hT hf hs
  exact priced p K₁ g hd h hu hq hw hv hl hD hi hT ha hb hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Insert
end
