module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every large enough radial cutoff agrees with the spherical source
on the region used for screening. The box estimate therefore applies
uniformly in the cutoff and in the subsequent bit depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Equator.Loop.Time.Light
open Condition.Mesh (sample sample_apply sample_fold sample_nonneg location norm_location dose_pos)
open Condition.Quantum (state)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future space)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing} {Δ τ K : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hd : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ)

theorem near_lower (hΔ : Δ < 3) {x : Point 2} (hx : ‖x‖ ≤ K+1) :
    (1+(K+1)^2)^(-(3-Δ)) ≤ Sphere.weight (3-Δ) x := by
  have hr := (Collision.Ring.radius_le_two_norm x).trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  have hr' := pow_le_pow_left₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) hr 2
  exact rpow_le_rpow_of_nonpos (by positivity : 0 < (1 + radius x^2/4))
    (by linarith only [hr']) (neg_nonpos.mpr (sub_nonneg.mpr hΔ.le))

include hν hS hp ha hl hd hc in
theorem radial_screen (c : Spacing) (hΔ : Δ < 3) (hK : 0 < K) (hτ : τ < 1) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let M := T^(1/(3-Δ))
      ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 → ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ᶠ m in atTop,
        Screen (a i).val (sample (Collision.adjust c (probeUnit ν S p)) (a i)
          (trimmed n (fun x => T * Sphere.weight (3-Δ) x)) m) K b (1/(M*b)^k) := by
  let z := Collision.adjust c (probeUnit ν S p)
  let α := (1+(K+1)^2)^(-(3-Δ))
  have hα : 0 < α := Real.rpow_pos_of_pos (by positivity) _
  have hg := Condition.Mesh.screen hν hS hp ha hl hd hc c hτ hK hα zero_le_one k
  have ht := tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr hΔ))
  filter_upwards [eventually_gt_atTop 0,ht.eventually hg] with T hT h
  intro M b hb hb'
  let F := fun x => T * Sphere.weight (3-Δ) x
  have he : (T^(1/(3-Δ)))^(3-Δ) = T := by
    rw [← rpow_mul hT.le,one_div,inv_mul_cancel₀ (sub_pos.mpr hΔ).ne',rpow_one]
  filter_upwards [trimmed_eq_on F (K+1)] with n hn
  filter_upwards [h b hb hb'] with i hi
  filter_upwards [hi] with m hm
  have hT' := trimmed_upper (Upper.spherical (3-Δ) hT.le) n
  apply hm (sample z (a i) (trimmed n F) m) (sample_fold z (a i) _ m)
    (sample_nonneg z (a i) hT'.nonneg m)
  · intro x _
    rw [sample_apply,he,one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (dose_pos z _).le
    exact (hT'.le _).trans (mul_le_of_le_one_right hT.le (Sphere.weight_le
      (sub_nonneg.mpr hΔ.le) _))
  intro x hx
  have hx' : ‖location (a i) x.val‖ ≤ K+1 := by
    rw [norm_location]
    exact hx.trans (add_le_add le_rfl hb')
  rw [sample_apply,he,hn _ hx']
  refine mul_le_mul_of_nonneg_right ?_ (dose_pos z _).le
  rw [mul_comm α]
  exact mul_le_mul_of_nonneg_left (near_lower hΔ hx') hT.le

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {V : Ultrafilter Index} {U : Ultrafilter ℕ}
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {j : space Q →ₗᵢ[ℂ] H}
    {t : ℕ → ℝ}

def Samples {c : ℝ} (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (j : space Q →ₗᵢ[ℂ] H)
    (z : Collision.UnitFn) (a : ℕ → Spacing) : Prop :=
  ∀ {A : ℝ} {F : Point 2 → ℝ} {Y : Lp ℝ 2 Q.toMeasure}, 0 < A → Upper (3-Δ) A F →
    HasCompactSupport F → DensityReads hu (future.indicator F) Y →
    ∀ hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure,
    Ultra.vector V (state (fun i => sample z (a i) F)) = J (j (fieldSource hy))

include hν hS hp ha hl hd hc in
theorem Samples.compact {u : ℝ} {hU : Stress.UnitCovariance (Q.map fun w => u • w) Δ}
    {c : Spacing} (hs : Samples hU J j (Collision.adjust c (probeUnit ν S p)) a)
    (hΔ : Δ < 3) (hu : (U : Filter ℕ) ≤ atTop)
    (he : ∀ i, (a i).val = Real.exp (-t i)) (hK : 0 < K) (hτ : τ < 1) (k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let M := T^(1/(3-Δ))
      ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
        CompactScreen hU J j t U (fun x => T * Sphere.weight (3-Δ) x) K b (1/(M*b)^k) := by
  filter_upwards [eventually_gt_atTop 0,radial_screen hν hS hp ha hl hd hc c hΔ hK hτ k]
    with T hT ht
  intro M b hb hb'
  unfold CompactScreen
  filter_upwards [ht b hb hb'] with n hn Y hy hY
  refine ⟨_,hs hT (trimmed_upper (Upper.spherical (3-Δ) hT.le) n)
    (trimmed_compact _ _) hY hy,?_⟩
  filter_upwards [hn.filter_mono hu] with i hi
  rw [← he i]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
