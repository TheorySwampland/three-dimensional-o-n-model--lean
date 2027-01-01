module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In a small parent panel the positive orders use the same
test budgets as the centered estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable [Nonempty A] {r M N o : ℕ} {C : ℝ} {P Q : Letters A} {F : Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

open Integrability (field_order budget budget_le tariff rough_le)

theorem panel (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries P S x) (hQ : ∀ S x, 0 < entries Q S x)
    (hh : Homogeneous P) (he : K.push P = Q) (hδ : 0 < δ) (hk : 2 ≤ k)
    (hH : Decays P (field_order d k t u) δ 1 H) (hn : n ≤ M)
    {f : Test A n} (hf : Input P (input d k) t (u+d+2) z T f) :
    Input Q k t u z (budget m d M*T) (posterior hc hp M d H (lift hn f)) := by
  have h₁ := Integrability.panel (t := t+1+u) hc hp hQ hh he hf.positive hf.small hδ hk
    (hH.mono (le_max_right _ _) le_rfl le_rfl) hn f hf.high
    (by rw [show t+1+u+d+1 = t+(u+d+2) by omega]; exact hf.low)
  have h₂ := Update.Ring.posterior_price hc hp hQ hh he (by omega : 0 < k) hδ one_pos
    (hH.mono (le_max_left _ _) le_rfl le_rfl) hn f
  have hu := h₂.trans (mul_le_mul (rough_le _ _ _) hf.high (Reverse.normAt_nonneg ..)
    ((Update.Ring.rough_nonneg m d M one_pos).trans (rough_le _ _ _)))
  have hb := (Reverse.normAt_nonneg ..).trans hu
  exact ⟨hf.positive,hf.small,hb,hu,h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hf.positive.le hf.small (by omega)) hb)⟩

theorem price (hc : Meet.Mixing.Interior K)
    (hp : ∀ S x, 0 < entries P S x) (hQ : ∀ S x, 0 < entries Q S x)
    (hh : Homogeneous P) (he : K.push P = Q) (hδ : 0 < δ) (hk : 2 ≤ k)
    (hE : 0 < E) (hH : Decays P (field_order d k t u) δ E H)
    (hF : Local Q k t u B o C F) (hC : 0 ≤ C)
    (hv : v ∈ box (spread B o)) (hM : M ≤ room B o) (hn : n ≤ M)
    (h : τ v (box M) ⊆ box N)
    {f : Test A n} (hz : gain (-(B:ℝ)) o ≤ z)
    (hf : Input P (input d k) t (u+d+2) z T f) :
    |F (place h (posterior hc hp M d H (lift hn f)))| ≤
      tariff m d*(1+(M:ℝ))^(3*d)*(C*E^d)*(z^t*T) := by
  let V := E⁻¹ • H
  have hV : Decays P (field_order d k t u) δ 1 V := by
    simpa only [abs_of_pos (inv_pos.mpr hE),inv_mul_cancel₀ hE.ne'] using hH.scale E⁻¹
  have hi := hF M hM v hv h _ hz (panel hc hp hQ hh he hδ hk hV hn hf)
  change |reading hc hp d H (F.comp (place h)) (lift hn f)| ≤ _
  rw [show H = E • V from (smul_inv_smul₀ hE.ne' H).symm,Update.Clip.reading_scale,
    LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (pow_pos hE d)]
  refine (mul_le_mul_of_nonneg_left hi (pow_pos hE _).le).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (budget_le m d M) (by positivity)) hf.scale)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
