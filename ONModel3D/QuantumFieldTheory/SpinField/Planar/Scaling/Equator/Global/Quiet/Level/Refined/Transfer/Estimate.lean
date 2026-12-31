module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Transfer.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer signed readings to the even state. Only continuity
along the normalized sequence for a fixed test is needed. All
quantitative constants are independent of the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer

open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Quarter (Square)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B F : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C ε P : ℝ} {m n : ℕ} {f : H → ℝ}

open Blend (loss loss_pos Polynomial Affine)

def Stable (M : VonNeumannAlgebra H) (Ω : H) (f : H → ℝ) : Prop :=
  ∀ {x : H} {v : ℕ → H} {b : ℝ}, ‖x‖ = 1 → (∀ n, ‖v n‖ = 1) →
    (∀ n, Prepares M Ω (v n) b) → Tendsto v atTop (𝓝 x) →
    Tendsto (fun n => f (v n)) atTop (𝓝 (f x))

variable [Nontrivial H]

theorem initial (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (e : Stable M Ω f) (q : Square M Ω x C) (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1)
    (hC : 0 ≤ C) (hk : 4 ≤ k) (hc : C ≤ k) (hm : 2*(m:ℝ) ≤ k) :
    ∃ Y, Fit M Ω x k Y ∧ |f x - f (Y Ω)| ≤ 256*P*weight m k := by
  obtain ⟨V,hV,hp',ht⟩ := sequence q hΩ hx hC (by linarith only [hk]) hc
  have hv := hV 0
  rw [Nat.cast_zero,add_zero] at hv
  exact ⟨V 0,hv,tail h a hp hk hm hV (e hx (fun n => (hV n).unit) hp' ht)⟩

def error (P : ℝ) (m : ℕ) (k ε : ℝ) := 1024 * P * loss (5*k) m * (ε+exp (-k))

theorem estimate (h : Polynomial M Ω f P m) (a : Affine M Ω f) (hp : 0 ≤ P)
    (e : Stable M Ω f) (q : Square M Ω x C) (q' : Square M Ω y C) (v : Quarter.Even M Ω x y ε)
    (hΩ : ‖Ω‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hC : 0 ≤ C) (hk : 4 ≤ k) (hc : C ≤ k) (hm : 2*(m:ℝ) ≤ k)
    (he : 0 ≤ ε) (he' : ε+4*exp (-k) ≤ 1) :
    |f x + f y - 2*f Ω| ≤ error P m k ε := by
  obtain ⟨Y,hY,h₁⟩ := initial h a hp e q hΩ hx hC hk hc hm
  obtain ⟨Z,hZ,h₂⟩ := initial h a hp e q' hΩ hy hC hk hc hm
  obtain ⟨W,hW,hn,hu,hw⟩ := mean hY hZ
  have ht := close v hx hy hY hZ hw
  have hi : 1 ≤ 5*k := by linarith only [hk]
  have hl := loss_pos hi m
  have h₃ : exp (-(5*k)) ≤ ε+4*exp (-k) := by
    linarith only [he,exp_pos (-k),exp_le_exp.mpr (show -(5*k) ≤ -k by linarith only [hk])]
  have h₄ : ‖W‖*exp (-(5*k)) ≤ ε+4*exp (-k) := by
    refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans ?_
    rw [← exp_add]
    linarith only [he,exp_pos (-k),exp_le_exp.mpr (show 3*k+ -(5*k) ≤ -k by linarith only [hk])]
  have h₅ := Blend.compare a (h.price a hp hi) hΩ hW hu (mul_nonneg hp hl.le)
    ((exp_pos _).trans_le h₃) he' (exp_pos _) h₃ h₄ ht
  have hh := a.pair ⟨_,hY.remote,rfl⟩ ⟨_,hZ.remote,rfl⟩ ⟨_,hW,rfl⟩ ⟨_,hW,rfl⟩ hw
  unfold weight at h₁ h₂
  rw [abs_le,error]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₅,hh,
    show 0 ≤ P*loss (5*k) m*ε by positivity,
    show 0 ≤ P*loss (5*k) m*exp (-k) by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Transfer
