module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Normalize

/-! # Displacement bounds on unnormalized finite transfer matrices -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open Frequency
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Use the unnormalized transfer on the finite torus. The two outer
heat factors always account for the same total duration. -/
def experiment (K X Y : Matrix I I ℂ) (odd : Bool) (m L : ℕ) :=
  (∑ j ∈ Finset.range (100*m+1), (test odd m).coeff j •
    (K^(2*L-2*j) * X * K^(2*j) * Y * K^(2*L))) -
  (∑ j ∈ Finset.range (100*m+1), (Frequency.phase odd * (test odd m).coeff j) •
    (K^(2*L) * Y * K^(2*j) * X * K^(2*L-2*j)))

theorem experiment_apply (K X Y : Matrix I I ℂ) (odd : Bool) (m L : ℕ) :
    let T := toEuclideanCLM (n := I) (𝕜 := ℂ)
    T (experiment K X Y odd m L) = displaced ((T K)^2) (T X) (T Y) odd m L := by
  dsimp only
  simp only [experiment,displaced_square,map_sub,map_sum,map_smul,map_mul,map_pow]

theorem experiment_norm (K X Y : Matrix I I ℂ) (hK : 0 < ‖K‖)
    (odd : Bool) (m L : ℕ) (hL : 100*m < L) {ε : ℝ}
    (h : let T := toEuclideanCLM (n := I) (𝕜 := ℂ)
      ‖displaced ((T K)^2) (T X) (T Y) odd m L * T K‖ ≤ ‖K‖^(4*L+1)*ε)
    {L' : ℕ} (hl : L+1 ≤ L') :
    ‖experiment K X Y odd m L'‖ ≤ ‖K‖^(4*L')*ε := by
  let T := toEuclideanCLM (n := I) (𝕜 := ℂ)
  have hu := normalized_displaced_mono (T K) (T X) (T Y) ‖K‖ hK le_rfl odd m L hL h hl
  rw [displaced_smul_square _ _ _ _ _ _ _ (by omega),norm_smul,
    norm_pow,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hK.le),inv_pow] at hu
  rw [← l2_opNorm_toEuclideanCLM,experiment_apply]
  exact (inv_mul_le_iff₀ (pow_pos hK _)).mp hu

theorem experiment_gain (j k l m L : ℕ) (hm : 0 < m) (hL : 100*m < L)
    {L' : ℕ} (hl : L+1 ≤ L') :
    let s := 2*2^j
    let h := 4*L-1
    let p := 2*L-1
    ∀ᶠ n in Filter.atTop, ∀ (X Y : Matrix (State n s k l) (State n s k l) ℂ)
      (F G : Local (Angular.Bits n) k l), represents X F → represents Y G →
      let K := Flat.layer n (period s k) (period s l)
      (∀ u v, ratio K X u v * ratio K Y u v = ratio K (X*Y) u v) →
      (∀ u v, ratio K Y u v * ratio K X u v = ratio K (Y*X) u v) →
      ∀ odd : Bool,
      ‖(small (signal odd m (shot h p F G))).trace‖ ≤ Real.exp (price h k l - 16*m) →
      ‖experiment K X Y odd m L'‖ ≤ ‖K‖^(4*L') * Real.exp (-(m:ℝ)) := by
  dsimp only
  filter_upwards [displacement_gain j k l m L hm hL] with n hn X Y F G hx hy hxy hyx odd hs
  exact experiment_norm _ _ _ (Flat.layer_norm_pos _ _ _) odd m L hL
    (hn X Y F G hx hy hxy hyx odd hs) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
