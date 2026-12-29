module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Suppression

/-! The two return errors have a fixed ratio to the marked clock.
One reverse estimate therefore suppresses the entire isolated
crossing at the inner-to-outer volume price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

variable (τ : Band)
local notation "ν" => XY.freeState τ

open Record.Contact (word Admitted outer around_mem disk embed preserve Frame Detected Admissible)
variable {R : ℝ} {B : ℕ}


open Record.Contact (Bad Clear clear nearby_of_admitted region centers region_cover around_dist)
variable {t s δ : ℕ} {L : ℝ}
open Record.Contact (coefficient coefficient_pos constant isolated isolated_one centers_many cube_upper cube_lower)
variable {f : Site → ℝ}

open Record.Contact (space shrink)
variable {l p r : ℕ}

theorem suppression
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U) (he : 0 ≤ ε)
    (hij : i + V.L ≤ j) (hd : 10*2^i ≤ δ) (hs : 4*δ ≤ s) (hj : δ ≤ 2^j)
    (hl : 4*(δ:ℝ) < L)
    (ho : Occupation τ V U N j) (ht : ∀ z, Replay τ V K N i j z R)
    (ha : returns τ V N j (6*δ) (L/2) ≤ ε * clock ν j)
    (hb : returns τ V N j (R+10*↑(2^i:ℕ)) δ ≤ ε * clock ν j)
    (hr : Reverse τ V N j ((s:ℝ)/4) L ε) :
    cost τ j (isolated V j s δ (N := N)) * weight τ i ≤
      constant V U K * ε * weight τ j := by
  obtain ⟨f,hf,hf',h⟩ := price τ hU ho (space hm hij) (hd.trans hj) hd hs hl ha hb hr
  have hu := stack_upper τ he (hd.trans hj) hf hf' h
  have hb := stack_lower τ hK ht (V.small hij) (by omega)
    (show 2^i ≤ δ by omega) (show 2*2^i ≤ s by omega)
  exact cancel τ hU he (cost_nonneg τ ..)
    (hb.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg K)))

theorem suppression_dyadic
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U) (he : 0 ≤ ε)
    (hkl : k+2 ≤ l) (hpl : p+3 ≤ l) (hlr : l+4 ≤ r) (hr : V.L ≤ r) (hrj : r ≤ j)
    (ho : Occupation τ V U N j)
    (ht : ∀ z, Replay τ V K N (j-r) j z (B * (2:ℝ)^(j-r)))
    (ha : returns τ V N j (6 * (2:ℝ)^(j-l)) ((2:ℝ)^(j-p)/2) ≤ ε * clock ν j)
    (hb : returns τ V N j ((B+10:ℝ) * 2^(j-r)) ((2:ℝ)^(j-l)) ≤ ε * clock ν j)
    (hq : Reverse τ V N j ((2:ℝ)^(j-k)/4) ((2:ℝ)^(j-p)) ε) :
    apart τ V j k l N * weight τ (j-r) ≤
      constant V U K * ε * weight τ j := by
  obtain ⟨hd,hs,hl⟩ := shrink hkl hpl hlr hrj
  refine suppression (L := (2:ℝ)^(j-p)) τ hm hK hU he (by omega) hd hs
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) ?_ ho ht ?_ ?_ ?_
  · simpa using hl
  · simpa using ha
  · simpa only [Nat.cast_pow,Nat.cast_two,add_mul] using hb
  · simpa using hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
