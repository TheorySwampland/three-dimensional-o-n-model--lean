module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Lipschitz
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Account
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the cost of the localized sensor on a common spatial
scale for the two curvature values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

def vary (d : Data) (τ : ℝ) : Data := { d with s := τ }

def cost (R : ℝ) := (1+(1/4)/side R)^(1/8:ℝ)/side R^3

def boost (s ℓ : ℝ) := ℓ^10*s^(7/8:ℝ)

theorem cost_pos (hr : 0 < R) : 0 < cost R := by unfold cost side; positivity

namespace Box
variable (b : Box d u R ℓ x)
include b

theorem gain_pos : 0 < boost d.s ℓ := by
  have := b.curvature_pos
  have := b.length_pos
  unfold boost
  positivity

theorem gain_le : d.s*ℓ^2 ≤ boost d.s ℓ := by
  rw [boost,mul_comm d.s]
  refine mul_le_mul (pow_le_pow_right₀ (by linarith only [b.large]) (by decide))
    ?_ b.curvature_pos.le (by positivity)
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge b.curvature_pos b.one
    (by norm_num : (7/8:ℝ) ≤ 1)

theorem toll (he : 1 ≤ E) :
    (tile d u R x).toll (1/4) E / (tile d u R x).factor ≤ 2*E*cost R := by
  let P := tile d u R x
  have h := b.extent
  have hy : side R ≤ P.side*P.speed := le_mul_of_one_le_right h.le b.speed.1
  have hz := h.trans_le hy
  have hp : 0 ≤ E := zero_le_one.trans he
  unfold Tile.toll Tile.factor cost
  rw [← mul_div_assoc]
  refine div_le_div₀ (by positivity) ?_ (by positivity)
    (pow_le_pow_left₀ h.le hy 3)
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity : 0 ≤ 1+(1/4)/(P.side*P.speed))
      (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) h hy) 1) (by norm_num))
    (by positivity)

theorem assembly (h : (tile d u R x).AmplitudeBound (window d R) A) :
    ∃ X, (tile d u R x).Reader d.F d.w d.ε (window d R) X :=
  Tile.assembly b.valid.law b.valid.space b.valid.bounded b.valid.field
    b.curvature_pos b.valid.positive fun i => (h i).1

end Box

structure Coeff (F G L E K : ℝ) : Prop where
  amplitude : ∀ {d u R ℓ x}, Box d u R ℓ x →
    (tile d u R x).AmplitudeBound (window d R) (F*R)
  change : ∀ {d d' u R ℓ x}, Box d u R ℓ x → Box d' u R ℓ x →
    deep d → deep d' → d.t = d'.t → d'.s ≤ d.s → 10^6*d.s ≤ R →
    ∀ i (v : Point 2), ‖v‖ ≤ 1 → Bounded
      ((tile d u R x).amplitude (window d R) i -
        (tile d' u R x).amplitude (window d' R) i) v 6 (G*R*(d.s*ℓ^2))
  regular : ∀ {d u R ℓ x}, Box d u R ℓ x →
    (tile d u R x).Regular (1/4) L (aim d x)
  test : Tile.TestBound L E
  sensor : ∀ {d u R ℓ x τ}, Box d u R ℓ x → Box (vary d τ) u R ℓ x →
    d.s/2 ≤ τ → τ ≤ d.s → 10^6*d.s ≤ R →
    ∀ z : Point 2, ‖z‖ ≤ 1 → Final.Moment.Test (1/4) (aim d x)
      (fun w => ((tile d u R x).test z w/(tile d u R x).factor -
        (tile (vary d τ) u R x).test z w/(tile (vary d τ) u R x).factor) /
          (K*boost d.s ℓ*cost R))
  first : 0 < F
  second : 1 ≤ G
  third : 1 ≤ E
  fourth : 1 ≤ K

theorem coeff : ∃ F G L E K, Coeff F G L E K := by
  obtain ⟨F,hF,hf⟩ := Amplitude.price
  obtain ⟨G,hG,hg⟩ := Amplitude.change_bound
  obtain ⟨L,hL,hl⟩ := Box.regular
  obtain ⟨E,hE,he⟩ := Tile.test_bound L
  obtain ⟨K,hK,hk⟩ := Tile.curvature_sensor L hL
  refine ⟨F,G,L,E,K,hf,hg,hl,he,?_,hF,hG,hE,hK⟩
  intro d u R ℓ x τ b c hs ht hr z hz
  have hh := hk (tile d u R x) (tile (vary d τ) u R x) (1/4) (aim d x) ℓ
    (by linarith only [b.large]) b.curvature hs ht rfl b.valid.time rfl rfl b.narrow rfl
    (b.fits.trans (by norm_num)) rfl (b.middle hr) (b.radius.trans (by linarith only [b.large]))
    b.center_side (hl b) (hl c) b.patch c.patch z hz
  rw [show K*boost d.s ℓ*cost R =
      K*ℓ^10*d.s^(7/8:ℝ)*(1+1/4/side R)^(1/8:ℝ)/side R^3 by unfold boost cost; ring]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
