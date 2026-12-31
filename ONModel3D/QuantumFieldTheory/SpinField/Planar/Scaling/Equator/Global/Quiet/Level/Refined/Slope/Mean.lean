module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Arc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error in replacing an arc by its two endpoints and the
error in the radial estimate have separate exponents. Average
over the actual finite set of longitudes before integrating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

open Refined.Bow (Bounds Requires Readout)
open Refined.Reading (arcMean angle roll)
open Loop.Ratio (radius)

variable {n : ℕ} {F : Readout} {v : ℝ → ℝ} {t : ℝ × ℝ → ℝ}
    {a : ℝ} {u : ℕ → ℝ × ℝ → ℝ}

def Listed (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ (n i : ℕ) (e : Bool), Terminal.ArcListed t (Bow.step n e) (angle n i)

theorem requires_arc : Requires Listed := by
  unfold Listed
  exact Requires.all fun n => Requires.all fun i => Requires.all fun e =>
    Terminal.requires_arc (Bow.step n e) (angle n i)

def mean (n : ℕ) (u : ℕ → ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  (∑ i ∈ Finset.range (32*n), u i z) / (32*(n:ℝ))

theorem mean_bound (hn : 0 < n) (h : ∀ i, Bounds a (u i)) :
    Bounds a (mean n u) := by
  have hh := (Bounds.sum (Finset.range (32*n)) (fun i _ => h i)).scale
    (show 0 ≤ (32*(n:ℝ))⁻¹ by positivity)
  rw [Finset.card_range,Nat.cast_mul,Nat.cast_ofNat,inv_mul_cancel_left₀ (by positivity)] at hh
  exact hh.congr fun _ _ => div_eq_inv_mul ..

def residual (F : Readout) (v : ℝ → ℝ) (n : ℕ) (e : Bool) (k : ℕ) (z : ℝ × ℝ) :=
  arcMean n (F z) (radius z) (Bow.step n e) -
    mean n (fun i z => F z (Bow.cap z z.1 (angle n i))) z -
    Bow.radial v (Bow.step n e) k z

theorem residual_bound {a b : ℝ} {e : Bool} {k : ℕ} (hn : 0 < n)
    (ha : ∀ i, Bounds a (fun z =>
      F z (roll (angle n i) (Physical.arc 0 (Bow.step n e) (radius z))) -
        F z (Bow.join z z.1 (angle n i) (angle n i + Bow.step n e))))
    (hb : ∀ i, Bounds b (Bow.discrepancy F v (angle n i) (Bow.step n e) k)) :
    Bounds (a+b) (residual F v n e k) := by
  refine (mean_bound hn (fun i => (ha i).add (hb i))).congr fun z _ => ?_
  simp only [residual,arcMean,Reading.average,mean,Bow.discrepancy,Bow.rise,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

def error (F : Readout) (v : ℝ → ℝ) (B : ℕ) (e : Bool) (j : ℕ) (z : ℝ × ℝ) :=
  (2*π / mesh e j) * residual F v (2^j) e (depth B (mesh e j)) z

def Controlled (F : Readout) (v : ℝ → ℝ) (B : ℕ) (e : Bool) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ j in atTop, Bounds (ε j) (error F v B e j)

theorem controlled (hl : Listed t) (ha : Terminal.Arc F t) (hb : Bow.Fan.Schedule F v) :
    ∃ B : ℕ, 0 < B ∧ ∀ e, Controlled F v B e := by
  obtain ⟨A,hA,α,hα,a,ha,hu⟩ := ha
  obtain ⟨B,hB,C,hC,γ,hγ,b,hb,hv⟩ := hb
  refine ⟨B,by omega,fun e => ⟨fun j => 2*π*(A*mesh e j^α+C*mesh e j^γ),?_,?_⟩⟩
  · have ht := (shrinks e).mono_right nhdsWithin_le_nhds
    have hm := (((ht.rpow_const (.inr hα.le)).const_mul A).add
      ((ht.rpow_const (.inr hγ.le)).const_mul C)).const_mul (2*π)
    rw [zero_rpow hα.ne',zero_rpow hγ.ne',mul_zero,mul_zero,add_zero,mul_zero] at hm
    exact hm
  filter_upwards [small e ha,small e hb,small e one_pos] with j h₁ h₂ h₃
  let n : ℕ := 2^j
  let k := depth B (mesh e j)
  have hh := residual_bound (e := e) (k := k) (pow_pos (by decide : 0 < (2:ℕ)) j)
    (fun i => hu _ h₁ _ (hl n i e)) (fun i => hv n i e k h₂ (chosen B h₃).2)
  have hp := h₁.1
  have he : (2*π / mesh e j)*(A*mesh e j^(1+α)+C*mesh e j^(1+γ)) =
      2*π*(A*mesh e j^α+C*mesh e j^γ) := by
    rw [rpow_add hp,rpow_add hp,rpow_one]
    field_simp
  rw [← he]
  exact hh.scale (div_nonneg (mul_pos two_pos pi_pos).le hp.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
