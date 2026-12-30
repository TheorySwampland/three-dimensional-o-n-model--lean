module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Energy.Reading
import Mathlib.Tactic.FieldSimp

/-! A common cube and color average of the layers. It preserves every
moment budget and commutes with the likelihood window used to compare
two physical reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory NonGaussian Reference
open Meet.Restart
open Meet.Reading (event measurable_event)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site digit)
open Spin (carryWord)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} (β : Group3 →* Equiv.Perm A)

def rotate (a : Group3) (f : ∀ r, Word A r → ℝ) (r : ℕ) (x : Word A r) : ℝ :=
  f r (carryWord β a r x)

def average (f : ∀ r, Word A r → ℝ) : ∀ r, Word A r → ℝ :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ a, rotate β a f

theorem average_apply (f : ∀ r, Word A r → ℝ) (r : ℕ) (x : Word A r) :
    average β f r x = (Fintype.card Group3:ℝ)⁻¹ * ∑ a, f r (carryWord β a r x) := by
  simp only [average,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,rotate]

theorem carry_mul (a b : Group3) (r : ℕ) (x : Word A r) :
    carryWord β a r (carryWord β b r x) = carryWord β (a*b) r x := by
  funext i
  change β a (β b (x ((digit b.1 r).symm ((digit a.1 r).symm i)))) =
    β (a*b) (x ((digit (a*b).1 r).symm i))
  rw [map_mul]
  refine congrArg (fun j => β a (β b (x j))) (Subtype.ext ?_)
  change (site b.1).symm ((site a.1).symm i.val) = (site (a.1*b.1)).symm i.val
  rw [map_mul]
  rfl

theorem average_carry (f : ∀ r, Word A r → ℝ) (r : ℕ) (a : Group3) (x : Word A r) :
    average β f r (carryWord β a r x) = average β f r x := by
  simp only [average_apply,carry_mul]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulRight a) fun b => f r (carryWord β b r x))

variable [Fintype A] [MeasurableSpace A]

/-- Invariance of the letter law under site and color permutations. -/
def Symmetric (p : Letters A) : Prop :=
  ∀ a : Group3, p.map (Layer.relabel (site a.1) (β a)) = p

variable [MeasurableSingletonClass A]

def averaged {L : ℕ} (ν : ProbabilityMeasure Ω) (p : Letters A) (P : Recovery.Letter.Sensor A 0 L) :
    ∀ r, Word A r → ℝ := average β (fixed ν p P)

variable {β} {p q : Letters A} {k : ℕ} {d D : ℝ}

theorem symmetric_reported {L : ℕ} {ν : ProbabilityMeasure Ω} {P : Recovery.Letter.Sensor A 0 L} {κ δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (h : Reported ν p P κ δ) (hP : Spin.Covariant β (reader P)) :
    Symmetric β p := by
  intro a
  rw [← h.draw]
  refine Tagged.Omit.invariant_draw (reader P) (Spin.turn_law hν a⁻¹) fun σ i b => ?_
  have he := hP a⁻¹ σ (site a.1 i) b
  change ((reader P).read (Spin.turn a⁻¹ σ) (site a.1⁻¹ (site a.1 i))).mass (β a⁻¹ b) = _ at he
  rw [Spin.site_inverse',map_inv] at he
  exact he

theorem Symmetric.mass (h : Symmetric β p) (a : Group3) (r : ℕ) (y : Word A r) :
    entries p (box r) (carryWord β a r y) = entries p (box r) y := by
  have he : Layer.relabel (site a.1) (β a) ⁻¹' event (box r) y = event (box r) (carryWord β a r y) := by
    ext x
    change (box r).restrict (Layer.relabel (site a.1) (β a) x) = y ↔ (box r).restrict x = carryWord β a r y
    rw [← (carryWord β a r).injective.eq_iff]
    have hc : carryWord β a r ((box r).restrict (Layer.relabel (site a.1) (β a) x)) =
        (box r).restrict x := by
      funext i
      change β a ((β a).symm (x (site a.1 ((digit a.1 r).symm i).val))) = x i.val
      rw [Equiv.apply_symm_apply]
      exact congrArg x (congrArg Subtype.val ((digit a.1 r).apply_symm_apply i))
    rw [hc]
  change p.toMeasure.real (event (box r) (carryWord β a r y)) = p.toMeasure.real (event (box r) y)
  rw [← he,← map_measureReal_apply (Tagged.Omit.measurable_relabel _ _) (measurable_event _ _),
    show p.toMeasure.map (Layer.relabel (site a.1) (β a)) = p.toMeasure from
      congrArg ProbabilityMeasure.toMeasure (h a)]

theorem Symmetric.rotate_decays (h : Symmetric β p) (hp : ∀ V x, 0 < entries p V x)
    (a : Group3) {f : ∀ r, Word A r → ℝ} (hk : 0 < k) (hf : Decays p k d D f) :
    Decays p k d D (rotate β a f) := by
  have he (r : ℕ) : layer_size p k (rotate β a f) r = layer_size p k f r := by
    rw [layer_size,layer_size]
    apply (pow_left_inj₀ lpNorm_nonneg lpNorm_nonneg hk.ne').mp
    rw [← word_moment hp _ _ hk,← word_moment hp _ _ hk]
    refine Fintype.sum_equiv (carryWord β a r) _ _ fun y => ?_
    exact congrArg (· * |f r (carryWord β a r y)|^k) (h.mass a r y).symm
  refine ⟨?_,?_⟩ <;> simp only [he]
  · exact hf.summable
  · exact hf.bound

theorem Symmetric.average_decays (h : Symmetric β p) (hp : ∀ V x, 0 < entries p V x)
    {f : ∀ r, Word A r → ℝ} (hk : 0 < k) (hf : Decays p k d D f) :
    Decays p k d D (average β f) := by
  have h₁ := Decays.sum (S := univ) (fun a _ => h.rotate_decays hp a hk hf) hk
  have h₂ := h₁.scale (Fintype.card Group3:ℝ)⁻¹
  have hc : (0:ℝ) < Fintype.card Group3 := Nat.cast_pos.mpr Fintype.card_pos
  rw [sum_const,card_univ,nsmul_eq_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_cancel_left₀ hc.ne'] at h₂
  exact h₂

theorem variation_average (h : Symmetric β p) (h' : Symmetric β q) (f g : ∀ r, Word A r → ℝ) :
    Relative.variation p q (average β f) (average β g) = average β (Relative.variation p q f g) := by
  funext r y
  simp only [Relative.variation,Pi.sub_apply,average_apply,sharpen,Interior.sharp,Interior.good,h.mass,h'.mass]
  split_ifs <;> simp only [sum_sub_distrib,sum_const_zero,mul_sub,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
