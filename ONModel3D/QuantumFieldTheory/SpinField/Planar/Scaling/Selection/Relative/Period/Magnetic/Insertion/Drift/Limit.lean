module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Drift.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Sharp

/-! A normalized pair comparison determines the finite term of the pair integral at the original cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift

open Filter Module
open UniqueCFT.Rigidity.Arc (Jet)
open Selection.Return.Local.Response
attribute [local instance] jetGroup jetSpace jetComplete
open scoped Topology

variable {n : ℕ}
local notation "J" => Jet ℂ n

theorem normalize {k l : ℕ} {c : ℝ} {b : ℕ → ℝ}
    {F G : ℝ → J} {x d m δ Y Z : J} (hl : 0 < l)
    (hb : Tendsto b atTop (𝓝[>] (0:ℝ))) (hc : 0 < c)
    (he : ∀ j, b (j+k) = b j * c^l)
    (hY : Z * Y = 1)
    (hG : ∀ᶠ t in 𝓝[>] (0:ℝ), Z * G t = F (t*c))
    (h : Tendsto (fun t => G t - halveBy Y ((2:ℕ) • F t)) (𝓝[>] (0:ℝ)) (𝓝 d))
    (hx : ∀ μ : Dual ℝ J, Tendsto (fun j => μ (G (b j) -
      (2:ℕ) • (((j • m) + δ) * Y))) atTop (𝓝 (μ x))) :
    Tendsto (fun j => (1/2:ℝ) • F (b j) - j • m)
      atTop (𝓝 ((1/2:ℝ) • (Z*x) - (k/l:ℝ) • m + δ)) := by
  let L := (1/2:ℝ) • times Z
  have h₁ : Tendsto (fun t => (1/2:ℝ) • F (t*c) - (1/2:ℝ) • F t)
      (𝓝[>] (0:ℝ)) (𝓝 (L d)) := by
    refine ((L.continuous.tendsto d).comp h).congr' ?_
    filter_upwards [hG] with t ht
    rw [Function.comp_apply,two_nsmul,paired_constant]
    change (1/2:ℝ) • (Z * (G t - F t * Y)) = _
    rw [mul_sub,ht,mul_left_comm Z,hY,mul_one,smul_sub]
  have h₂ : Tendsto (fun j => (1/2:ℝ) • F (b j*c) - j • m) atTop (𝓝 (L x + δ)) := by
    refine (((L.continuous.tendsto x).comp (dual_limit hx)).add_const δ).congr' ?_
    filter_upwards [hb.eventually hG] with j hj
    change (1/2:ℝ) • (Z * (G (b j) - (2:ℕ) • ((j • m + δ) * Y))) + δ = _
    rw [mul_sub,hj,mul_smul_comm,mul_left_comm Z,hY,mul_one,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ (2:ℕ),Nat.cast_ofNat,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,
      one_smul]
    abel
  rw [sub_add_eq_add_sub]
  exact phase_limit (f := fun t => (1/2:ℝ) • F t) hl hb hc he h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Drift
end
