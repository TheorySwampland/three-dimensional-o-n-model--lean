module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common smaller box for each endpoint calibrates the covariance
charge. The price of the record uses the susceptibility of the larger
box, at the same temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open Scaling.Equator Window.Bridge Window.Bridge.High
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (misses)

variable {p A : ℝ}

def rate (D C p : ℝ) (R : ℕ) (E β : ℝ) :=
  2 * (4*C*C*shrink 16 C ((3-p)/2) (E*D^2) *
    (D*Window.Prediction.magnetic (XY.freeState β) R))^2

private theorem price_power {t W : ℝ} (h : 2*t^2 ≤ W) : 256*t^16 ≤ W^8 := by
  refine le_trans (b := (2*t^2)^8) ?_ (pow_le_pow_left₀ (by positivity) h _)
  rw [mul_pow,← pow_mul]
  norm_num
theorem pair (ht : Current.BoundedTwist) (hp : 3/2 < p) (hp' : p ≤ 2) (hA : 0 < A) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ (β : ℝ) (hβ : β ∈ Set.Icc (betaChi/2) betaChi) (r R : ℕ),
      R ≤ r → (∀ t ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A t) →
      ∀ {Λ P Q : Finset Site} {L R' : Window.Ramp.Panel} (l : L.support ⊆ Λ)
        (r' : R'.support ⊆ Λ) {ι : Type} [Fintype ι] (Y : Channel ↥Λ ι) (S : Finset ↥Λ)
        {M H W : ℝ} (_hm : 0 ≤ M) (_hl : L.Fits P M) (_hr : R'.Fits Q M)
        (_ha : ∀ i, 0 ≤ Y.amp i)
        (_hy : ∀ x, Y.price x ≤ 2*(M / boxSum (XY.freeState β) r))
        (_hh : 1 ≤ H) (_hw : 0 < W) (_hW : rate D C p R (6*M) β ≤ W)
        (_hx : ∀ x ∈ L.support, move x (box (R+1)) ⊆ Λ)
        (_hz : ∀ y ∈ R'.support, move y (box (R+1)) ⊆ Λ)
        (_hs : ∀ x ∈ L.support, ∀ y ∈ R'.support, ∀ z ∈ S,
          z.val ∉ move x (box R) ∧ z.val ∉ move y (box R))
        (_hd : ∀ x ∈ L.support, ∀ y ∈ R'.support, 2*(R:ℝ)+1 < dist x y),
        let g := freeGraph (Length.in_band hβ).1.le Λ
        let X := boxSum (XY.freeState β) r
        Y.info (panel L X l) (panel R' X r') g S ≤
          (M/X)^2 * 2 * ∑ x : ↥L.support, ∑ y : ↥R'.support,
            (H*W*(misses g S ⟨x.val,l x.property⟩ ⟨y.val,r' y.property⟩).toReal + W^2/H^6) := by
  obtain ⟨D,C,hD,hC,hh⟩ := Matched.pair ht hp hp' hA
  refine ⟨D,C,hD,hC,?_⟩
  intro β hβ r R hR hg Λ P Q L R' l r' ι _ Y S M H W hm hl hr ha hy hh' hw hW hx hz hs hd
  have hX := Length.positive (Length.in_band hβ) r
  refine information l r' Y (freeGraph (Length.in_band hβ).1.le Λ) S hX hm hl hr hw hh' ?_
  intro h h₁ k h₂ x y i j
  let Z := reports l r' Y (boxSum (XY.freeState β) r) h k
  have hprice (a) : Z.price a ≤ 6*M / boxSum (XY.freeState β) R :=
    (reports_price l r' Y hX hm hl hr hy h₁ h₂ a).trans
      (div_le_div_of_nonneg_left (by positivity) (Length.positive (Length.in_band hβ) _)
        (Length.mono (Length.in_band hβ) hR))
  exact (hh β hβ R hg Z S i j ⟨x.val,l x.property⟩ ⟨y.val,r' y.property⟩
    (hx _ x.property) (hz _ y.property)
    (hs _ x.property _ y.property) (hd _ x.property _ y.property)
    (reports_nonneg l r' Y _ _ _ ha) hprice).trans (price_power hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
end
