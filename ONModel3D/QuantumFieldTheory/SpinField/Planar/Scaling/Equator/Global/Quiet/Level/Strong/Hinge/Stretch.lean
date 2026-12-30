module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scaling the straight display about the point on its lower edge.
No open set in the three measurements contains that point, so two
concentric inversions suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set Real Metric
open Corner (circle flip flip_eq Circles)
open Corner.Thin (strip strip_open strip_negative strip_positive fee)
open Biarc
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {A F Y : Set ℂ} {l w a d : ℝ} {z : ℂ}

local notation "𝓜" => planeNet G.net

theorem stretch_strip (hl : 0 < l) (a b c : ℝ) :
    (fun z : ℂ => l • z) '' strip a b c = strip (l*a) (l*b) (l*c) := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    simp only [strip,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hl]
    exact ⟨mul_lt_mul_of_pos_left hu.1 hl,mul_lt_mul_of_pos_left hu.2.1 hl,
      mul_lt_mul_of_pos_left hu.2.2 hl⟩
  intro hz
  refine ⟨l⁻¹ • z,?_,smul_inv_smul₀ hl.ne' z⟩
  simp only [strip,mem_ofPred_eq,Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,
    abs_of_pos (inv_pos.mpr hl),inv_mul_lt_iff₀ hl,lt_inv_mul_iff₀ hl]
  exact hz

theorem stretch_algebra (q : Circles G) (hl : 0 < l) :
    ∃ J K : Conjugation H, J.act G.vacuum = G.vacuum ∧ K.act G.vacuum = G.vacuum ∧
      ∀ A : Set ℂ, IsOpen A → 0 ∉ A →
        K.image (J.image (𝓜 A)) = 𝓜 ((fun z => l • z) '' A) := by
  obtain ⟨h,hj⟩ := q 0 1 one_pos
  obtain ⟨k,hk⟩ := q 0 (√l) (sqrt_pos.mpr hl)
  refine ⟨mirror h,mirror k,modularConjugation_vacuum h.1 h.2,
    modularConjugation_vacuum k.1 k.2,fun A ha hn => ?_⟩
  have he : circle 0 1 = Corner.flip := by
    ext z : 1
    simp only [circle,zero_add,sub_zero,one_pow,one_smul]
  have hh : Corner.flip '' A = Corner.flip ⁻¹' A := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [mem_preimage,Corner.flip_twice]
    exact fun hz => ⟨_,hz,Corner.flip_twice z⟩
  have ho : IsOpen (Corner.flip '' A) := hh.symm ▸ Corner.isOpen_flip ha hn
  have hne : 0 ∉ Corner.flip '' A := by rwa [hh,mem_preimage,Corner.flip_zero]
  rw [hj A ha hn,he,hk _ ho hne,image_image]
  congr 1
  simp only [circle,zero_add,sub_zero,Corner.flip_twice,sq_sqrt hl.le]

theorem fee_scale (q : Circles G) (hΩ : ‖G.vacuum‖ = 1) (hl : 0 < l) (w W d : ℝ) :
    fee G (l*w) (l*W) (l*d) = fee G w W d := by
  obtain ⟨J,K,hJ,hK,he⟩ := stretch_algebra q hl
  have ht : 0 ∉ strip W (-W) 0 := fun h => lt_irrefl (0:ℝ) h.2.2
  have hb (x y : ℝ) : 0 ∉ strip x 0 y := fun h => lt_irrefl (0:ℝ) h.2.1
  have ha := J.charge_eq hΩ (𝓜 (strip W (-W) 0)) (𝓜 (strip W 0 W)).commutant (𝓜 (strip w 0 d))
  rw [hJ] at ha
  simp only [fee,← strip_negative,← strip_positive]
  rw [← ha,← K.charge_eq hΩ (J.image (𝓜 (strip W (-W) 0))) _ _,hK,
    J.image_commutant,K.image_commutant,he _ (strip_open _ _ _) ht,
    he _ (strip_open _ _ _) (hb W W),he _ (strip_open _ _ _) (hb w d)]
  simp only [stretch_strip hl,mul_zero,mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
