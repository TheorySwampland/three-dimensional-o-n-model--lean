module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Pair
import Mathlib.Tactic.Positivity

/-! Apply the two-scale cost at an arbitrary split of the orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Reference MeasureTheory Stress QFTInfra.Foundation
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet Letter.Packet.Field Letter.Packet.Field.Mixture
open Meet.Restart.Tagged.Omit (Influence)
open scoped Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m p r : ℕ}
    {Δ a κ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W : Reader A} {V : Field 2 → A → ℝ}

theorem monotone (hv : Tangent μ a φ V) {u v : ℕ} (huv : u ≤ v) :
    lpNorm (Variation V) u μ.toMeasure ≤ lpNorm (Variation V) v μ.toMeasure :=
  ENNReal.toReal_mono (variation_mem hv _).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast huv))

def decays (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A)
    (L : Module.End ℝ (Field 2 → A → ℝ)) (p : ℕ) (C q : ℝ) : Prop :=
  ∀ V, Tangent μ a φ V → ∀ n : ℕ, lpNorm (Variation ((L^n) V)) p μ.toMeasure ≤
    C * q^n * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure

set_option maxHeartbeats 1200000 in
theorem estimate (hμ : ConformalLaw μ Δ) (ha : a ≤ 1/2)
    (hc : Meet.Mixing.Interior K) (hk : Influence K κ) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1)
    (h : Contraction μ a φ (G Δ K W)) (hv : Tangent μ a φ V)
    (hp : 3 ≤ p) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hd : decays μ a φ (G Δ K W) (p-1) C q) {w M : ℕ}
    (hr : Remote μ ((2:ℝ)⁻¹^w) 1 ↑(4*M:ℕ)) (n u : ℕ) :
    lpNorm (Variation (((G Δ K W)^(n+u)) V)) p μ.toMeasure ^ p ≤
      cost p n w ((width m:ℝ)^3) κ
        (lpNorm (Variation (((G Δ K W)^u) V)) p μ.toMeasure)
        (C * q^u * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure)
        (((width m:ℝ)^3)^u * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure)
        ((((2:ℝ)⁻¹)^M)^w) := by
  let U := ((G Δ K W)^u) V
  have hu : Tangent μ a φ U := (h.iterate hv u).1
  have hp' : 0 < p := by omega
  have ht : 1 ≤ (2:ℝ)⁻¹^w * ↑((2:ℕ)^w) := by
    push_cast
    rw [← mul_pow,inv_mul_cancel₀ (by norm_num),one_pow]
  have he : ((2:ℝ)⁻¹^w)^(↑(4*M:ℕ):ℝ) = ((((2:ℝ)⁻¹)^M)^w)^4 := by
    rw [Real.rpow_natCast,Nat.mul_comm, pow_mul, pow_right_comm _ w M]
  have hs := pair hμ hp' ha hu hr ht (by positivity) he
  have hy : R μ p U ≤ (C * q^u * lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure)^p :=
    (Mixture.lower hp hu).trans (pow_le_pow_left₀ lpNorm_nonneg ((hd V hv u).trans
      (mul_le_mul_of_nonneg_left (monotone hv (by omega)) (by positivity))) _)
  have hz := pow_le_pow_left₀ lpNorm_nonneg
    (crude hc hμ (by omega : 0 < 2*p) hk hκ hκ' h hv u) p
  have hpair (i j : Site) (hij : ↑((2:ℕ)^w+1) ≤ ‖i-j‖) :=
    (hs i j hij).trans (add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num))
      (mul_le_mul_of_nonneg_left hz (by positivity)))
  rw [cost,pow_add,mul_apply_eq_comp,← moment_eq hp' (h.iterate hu n).1,
    ← moment_eq hp' hu]
  have hm : 0 ≤ lpNorm (Variation V) ↑(2*p:ℕ) μ.toMeasure := lpNorm_nonneg
  exact joint hc hμ hp' (by positivity) hk hκ h hu (by positivity) hpair n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
