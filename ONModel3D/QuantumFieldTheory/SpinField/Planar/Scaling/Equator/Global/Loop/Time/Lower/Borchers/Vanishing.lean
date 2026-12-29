module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Borchers.Analytic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! The translated projection coefficient vanishes identically after coalescing the zeros at time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Borchers

open Set Filter Metric
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Diamond.Domain
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Flow (Motion H)} {D : TubeAxis H}
    (ha : ∀ (t : ℝ) (x : H), D.act t x = V t x)
    {Ω : H} {P Z : H →L[ℂ] H} {δ u t : ℝ}

variable (hv : ∀ t, V t Ω = Ω)

include ha hv

theorem power_bound (hδ : 0 < δ) (hΩ : ‖Ω‖ = 1) (hP : IsStarProjection P)
    (hZ : IsStarProjection Z) (hc : ∀ t : ℝ, |t| < 2*δ → Commute P (translate V t Z))
    (hp : P * Z = 0) (n : ℕ) (ht : |t| ≤ δ/16) :
    ‖coefficient D Ω P Z t‖ ≤ (1/2:ℝ)^(n+1) := by
  have hcont : Continuous (fun u => ‖coefficient D Ω P (tower V Z u (n+1)) t‖) :=
    (continuous_const.inner ((D.act t).continuous.comp
      (tower_continuous ha Z (n+1) Ω))).norm
  have hlim := hcont.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  rw [tower_zero V hZ.isIdempotentElem.eq n] at hlim
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (δ/8)/((n:ℝ)+1) by positivity)] with u hu
  apply coefficient_bound ha hv hδ hΩ (hP.norm_le _) (hZ.norm_le _) hc hp _ hu.1 _ ht
  intro i hi
  have hh : (i : ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hi.le
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hu.1.le)]
  exact (mul_le_mul_of_nonneg_right hh hu.1.le).trans
    ((mul_comm _ _).le.trans ((lt_div_iff₀ (by positivity)).mp hu.2).le)

theorem vanishing (hδ : 0 < δ) (hΩ : ‖Ω‖ = 1) (hP : IsStarProjection P)
    (hZ : IsStarProjection Z) (hc : ∀ t : ℝ, |t| < 2*δ → Commute P (translate V t Z))
    (hp : P * Z = 0) (s : ℝ) : inner ℂ (P Ω) (V s (Z Ω)) = 0 := by
  have hz (t : ℝ) (ht : |t| ≤ δ/16) : coefficient D Ω P Z t = 0 := by
    have hlim : Tendsto (fun n : ℕ => (1/2:ℝ)^(n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact norm_le_zero_iff.mp (ge_of_tendsto hlim
      (.of_forall fun n => power_bound ha hv hδ hΩ hP hZ hc hp n ht))
  have h₁ := boundary_zero (upper D hΩ (hP.norm_le _) (hZ.norm_le _))
    (by positivity : 0 < δ/16) hz s (by simp)
  rwa [coefficient,hP.isSelfAdjoint.star_eq,ha] at h₁

end Borchers

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
