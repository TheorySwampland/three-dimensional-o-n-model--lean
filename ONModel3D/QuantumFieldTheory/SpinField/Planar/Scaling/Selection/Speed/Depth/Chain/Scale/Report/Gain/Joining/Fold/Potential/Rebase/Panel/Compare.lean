module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.Next
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use both likelihood cutoffs and the projected moment estimate to compare the two marked test readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap.Interpolation (whole)
open scoped Classical

variable {k d n : ℕ} {C₀ D E r : ℝ}

open Reference MeasureTheory
open Meet.Reading (positive project Hilbert)
open Meet.Taylor (table)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment NormLE)
open Actual.Reverse (normAt)
open Magnetic.Word.Probe (Reads)
open Recovery.Letter (Word)
open Real (exp)
variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ A X} {x : X} {s u : ℕ} {S : Finset Site}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ L x, 0 < entries p L x}
    {R : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ}
    {w : ℝ} {M : ℕ} {h : box u ⊆ S}

open Actual.Whitney.Dual (gate gate_cost)
open Actual.Reverse (Test normAt_nonneg)
open Chain.Scale.Report.Gain.Carrier.Spin (cut cut_bound cut_moment)
open Filter
open Meet (PositiveScale window)
open Actual.Residual (absorb_nat)
variable {q : Letters A} {l : Filter ℕ} {a ε : ℝ} {v b : Test A u}

section

def trim (w : ℝ) (v : Test A u) : Test A u := fun z => cut w⁻¹ (v z)

theorem small_cut {y : ℕ → ℝ} (hy : PositiveScale l y) (M : ℕ) :
    ∀ᶠ s in l, ∀ {p : Letters A} {u : ℕ} {v : Test A u},
    normAt p ((M+2)*2) v ≤ D → normAt p 2 (v-trim (y s) v) ≤ y s^M := by
  filter_upwards [hy.pos,absorb_nat hy (Nat.lt_succ_self M) (D^(M+2))] with s hs ht p u v hv
  have hw : normAt p 2 (v-trim (y s) v) ≤
      normAt p ((M+2)*2) v ^(M+2)/((y s)⁻¹)^(M+1) :=
    cut_moment (p := p) (inv_pos.mpr hs) v (by decide : 0 < 2) (M+1)
  rw [inv_pow,div_inv_eq_mul] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normAt_nonneg ..) hv _)
    (by positivity)).trans ht)

theorem chain {x y z : Test A u} (hx : normAt p 2 (x-y) ≤ D)
    (hy : normAt p 2 (y-z) ≤ E) : normAt p 2 (x-z) ≤ D+E := by
  have hu := (Change.norm_sub hx).chain (Change.norm_sub hy) (by decide)
  rw [(Hilbert.tests p).expand_sub] at hu
  exact hu.2

theorem other (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
    (h₁ : normAt p 2 (v-trim w v) ≤ ε)
    (h₂ : normAt q 2 (gate p q u (trim w v) - trim w v) ≤ ε)
    (h₃ : normAt q 2 (b + a • 1 - gate p q u v) ≤ ε) :
    normAt q 2 (b + a • 1 - trim w v) ≤ 4*ε := by
  have hu := (gate_cost hp hq (by decide : 0 < 2) _).trans
    (mul_le_mul_of_nonneg_left h₁ zero_le_two)
  rw [map_sub] at hu
  exact (chain h₃ (chain hu h₂)).trans_eq (by ring)

end

section

theorem payment {y : ℕ → ℝ} (hy : PositiveScale l y) (k M : ℕ) :
    ∀ᶠ s in l, count k * ((y s)⁻¹ * (4*y s^(M+8))) ≤ y s^(M+5) := by
  filter_upwards [hy.pos,absorb_nat hy (by omega : M+5 < M+7) (4*count k)] with s hs he
  rw [mul_left_comm (y s)⁻¹,pow_succ' (y s) (M+7),inv_mul_cancel_left₀ hs.ne']
  exact (le_of_eq (by ring)).trans he

theorem test_pair (hw : 0 < w) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hprice : count k * (w⁻¹ * (4*w^(M+8))) ≤ w^(M+5))
    (h : box u ⊆ S) (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
    {T : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ}
    (hR : Acts hp S R k w⁻¹ r) (hT : Acts hq S T k w⁻¹ r)
    (h₁ : normAt p 2 (v-trim w v) ≤ w^(M+8))
    (h₂ : normAt q 2 (gate p q u (trim w v) - trim w v) ≤ w^(M+8))
    (h₃ : normAt q 2 (b + a • 1 - gate p q u v) ≤ w^(M+8)) :
    Tested (total R k) (v ∘ project h - trim w v ∘ project h) (w^(M+5)) ∧
    Tested (total T k) (b ∘ project h + a • 1 - trim w v ∘ project h) (w^(M+5)) := by
  have ha := h₁.trans (le_mul_of_one_le_left (pow_pos hw _).le (by norm_num : (1:ℝ) ≤ 4))
  have hb := other hp hq h₁ h₂ h₃
  exact ⟨fun f hf => (hR.tested h (inv_pos.mpr hw).le hr hr' ha f hf).trans hprice,
    fun f hf => (hT.tested h (inv_pos.mpr hw).le hr hr' hb f hf).trans hprice⟩

end

section

open Actual.Ancestor.Insert (pair)

def sumWord (g : Word A u → Direction) (k : ℕ) : Test A u :=
  fun z => whole k (g z)

set_option maxHeartbeats 1700000 in
theorem compare (hw : 0 < w) (hw' : w ≤ 1) (hD : 0 < D) (hl : D*w ≤ 1)
    (hcut : omitted k D w + (compared k M w + omitted k D w) ≤ w^M)
    (hprice : count k * (w⁻¹ * (4*w^(M+8))) ≤ w^(M+5))
    (h : box u ⊆ S) (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x)
    {T : ℕ → ((↥S → A) → ℝ) →ₗ[ℝ] ℝ} {f : (↥S → A) → ℝ}
    {P Q : ((↥S → A) → Direction) → Direction}
    (hu : Terms k P R) (hv : Terms k Q T) (hf : ∀ z, |f z| ≤ 1)
    (hR : Acts hp S R k w⁻¹ (D*w)) (hT : Acts hq S T k w⁻¹ (D*w))
    (he : Similar (total R k) (total T k) (w^(M+6)))
    {g g' : Word A u → Direction}
    (hg : ∀ i ≤ k, normAt p 2 (fun z => coeff i (g z)) ≤ w⁻¹*(D*w)^i)
    (hg' : ∀ i ≤ k, normAt q 2 (fun z => coeff i (g' z)) ≤ w⁻¹*(D*w)^i)
    (h₁ : normAt p 2 (sumWord g k-trim w (sumWord g k)) ≤ w^(M+8))
    (h₂ : normAt q 2 (gate p q u (trim w (sumWord g k)) - trim w (sumWord g k)) ≤ w^(M+8))
    (h₃ : normAt q 2 (sumWord g' k + a • 1 - gate p q u (sumWord g k)) ≤ w^(M+8)) :
    |whole k (pair P f (g ∘ project h)) - whole k (pair Q f (g' ∘ project h))| ≤ w^M := by
  have hr := (mul_pos hD hw).le
  have h₀ : 1 ≤ w⁻¹ := one_le_inv₀ hw |>.mpr hw'
  obtain ⟨ha,hb⟩ := test_pair hw hr hl hprice h hp hq hR hT h₁ h₂ h₃
  exact result hw hD hl hcut hu hv hf (hR.priced h h₀ hr hg) (hT.priced h h₀ hr hg') he
    (Z := trim w (sumWord g k) ∘ project h)
    (fun _ => cut_bound (inv_pos.mpr hw).le _) ha hb

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase.Panel
end
