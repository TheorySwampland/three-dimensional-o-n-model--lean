module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Agree
import Mathlib.Tactic.Linarith

/-! The common mesh contribution cancels even after weighting the four perturbations. Thus the two finite forms agree exactly on the common tangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

open Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Read.Mix (direction)
open Tangent (delta)

variable {G : Ground H} {N : Set ℂ → VonNeumannAlgebra H} {J : H → ℝ}
    {s κ b δ i o : ℝ} {c : ℂ}

theorem difference (h : ∀ x, F x - J x = delta N Ω c b i o x) (x : H) :
    Echo.weight F x - Echo.weight J x = delta N Ω c b i o x := by
  rw [Echo.weight,Echo.weight,← mul_sub,h]
  by_cases hx : x = 0
  · subst x
    have he := Tangent.scale (M := N) (Ω := Ω) (c := c) (b := b) (i := i) (o := o)
      (x := 0) (by norm_num : (0:ℝ)<2)
    rw [smul_zero] at he
    rw [norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    linarith only [he]
  have hp := norm_pos_iff.mpr hx
  rw [direction,← Complex.ofReal_inv,Tangent.scale (inv_pos.mpr hp),inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ hp.ne')]

local notation "W₀" => placed (planeNet G.net) s

theorem common [TopologicalSpace.SeparableSpace H] (m : Refined.Surface.State G y s)
    (hr : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1) (p : Pair W₀ κ c b δ i o)
    (hz : Tangent.Both (W₀ (ball c i)) (W₀ (ball c o)) z G.vacuum)
    (h : ∀ x, F x - J x = delta W₀ G.vacuum c b i o x) :
    Echo.value F G.vacuum z = Echo.value J G.vacuum z := by
  have hh (a : ℂ) :
      response (Echo.weight F) G.vacuum (a • z) =
      response (Echo.weight J) G.vacuum (a • z) := by
    have he := Tangent.vanish m hr hΩ p (hz.smul a)
    unfold response at he ⊢
    linarith only [he,difference h (G.vacuum+a • z),difference h (G.vacuum-a • z)]
  rw [Echo.value,Echo.value,hh,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
