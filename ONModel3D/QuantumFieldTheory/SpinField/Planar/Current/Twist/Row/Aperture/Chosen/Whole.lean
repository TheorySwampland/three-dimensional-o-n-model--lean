module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Clock

/-! A small mean volume on the complete bridge suffices for control of
the next mark. The selected set may grow as the squared radii decrease. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen

open MeasureTheory Filter NonGaussian Threshold Bridge Bridge.Chain
open Long.Cone Long.Cone.Calm
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open scoped ENNReal Classical

open Bridge.Chain.Marks (lag)

variable {ν : Law} {N j : ℕ} {p A ε : ℝ}

theorem average_weight (ν : Law) (V : Annulus) (j : ℕ)
    {B : (↥(box N) → ℝ) → Set ↥(box N)} (hB : Seen B) (hm : Antitone B)
    (hs : ∀ s, ∀ x ∈ B s, x.val ∈ Contact.region V j)
    {Y : Reading ↥(box N)} {t θ : ℝ≥0∞} (hY : Measurable Y)
    (ht : ∀ s, lag (tile V j N) 1 s ≤ t * Y s) (hθ : θ ≠ 0) (hθ' : θ ≠ ⊤) :
    average ν V j N B ≤ t * (θ * whole ν j N (fun s => Y s * Y s) +
      (ENNReal.ofReal (extent V) / θ) * whole ν j N (fun s => volume j (B s))) := by
  have hx := volume_measurable hB j
  refine (average_whole ν V j hB hm).trans (le_trans ?_
    (mul_le_mul_right (weighted_bound hY hx (volume_bound hs) hθ hθ') t))
  unfold whole
  rw [mul_left_comm t,← final_scale _
    (show Measurable fun s => Y s * volume j (B s) from hY.mul hx)]
  refine mul_le_mul_right (final_mono _ zero_le_one (fun s _ _ => ?_)) _
  rw [← mul_assoc]
  exact mul_le_mul_left (ht s) _

private theorem arithmetic {G D C R : ℝ} (hε : 0 < ε) (hG : 0 < G)
    (hD : 0 < D) (hC : 0 < C) (hR : 0 < R) :
    let θ := ε / (2*D*C)
    let δ := ε * θ / (2*D*R)
    ENNReal.ofReal (D * G) * (ENNReal.ofReal θ * ENNReal.ofReal C +
      ENNReal.ofReal R / ENNReal.ofReal θ * ENNReal.ofReal δ) =
      ENNReal.ofReal (ε * G) := by
  intro θ δ
  have ht : 0 < θ := by unfold θ; positivity
  have hd : 0 < δ := by unfold δ; positivity
  rw [← ENNReal.ofReal_div_of_pos ht,← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold δ θ
  field_simp
  ring

theorem small_whole (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3)
    (hr : ∀ v, Adaptive.Record ν p A v) (V : Annulus) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ B : (↥(box N) → ℝ) → Set ↥(box N), Seen B → Antitone B →
        (∀ s, ∀ x ∈ B s, x.val ∈ Contact.region V j) →
        whole ν j N (fun s => volume j (B s)) ≤ ENNReal.ofReal δ →
        ENNReal.ofReal (Contact.unit ν j) *
          part (graph N) (ends j) [mark V j] (mark V j) (ends j) B 1 ≤
            ENNReal.ofReal (ε * Contact.clock ν j ^ 2) := by
  obtain ⟨η,hη,he⟩ := small hν hp hp' hr V hε
  obtain ⟨C,hC,hc⟩ := tile_square hν hp hp' hr V
  let D := boost (extra V)
  have hD : 0 < D := boost_pos _
  have hR := extent_pos V
  let θ := η / (2*D*C)
  have hθ : 0 < θ := by unfold θ; positivity
  let δ := η * θ / (2*D*extent V)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,hc] with j hj hj'
  filter_upwards [hj,hj'] with N hN hN'
  obtain ⟨Y,hY,ht,hy⟩ := hN'
  intro B hB hm hs hz
  apply hN B hB hs
  refine (average_weight ν V j hB hm hs hY ht (ENNReal.ofReal_pos.mpr hθ).ne'
    ENNReal.ofReal_ne_top).trans ?_
  exact (mul_le_mul_right (add_le_add (mul_le_mul_right hy _) (mul_le_mul_right hz _)) _).trans_eq
    (arithmetic hη (Contact.clock_pos hν _) hD hC hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen
