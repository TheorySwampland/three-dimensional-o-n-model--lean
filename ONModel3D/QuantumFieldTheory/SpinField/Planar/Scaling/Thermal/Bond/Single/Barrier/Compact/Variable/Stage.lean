module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Truncate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Truncate

import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A moving source stays inside the first resampling ball. Its
normalized prediction admits uniformly accurate local bounded tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

open StatisticalMechanics
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement

open History.Moment (DX)

variable {ν : Bond.State} {ρ K M : ℝ} {r n : ℕ} {X : Bond.Observable}

theorem stage_local {ν : Bond.State} (hn : 64 ≤ n) (hr : 64*r ≤ n)
    (hX : DependsOn X (box r : Set Site)) :
    DependsOn (stage ν n X) (inner n : Set Site) := by
  have hn' : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : 64*(r:ℝ) ≤ n := by exact_mod_cast hr
  have hsub : box r ⊆ ball ((n:ℝ)/16) :=
    box_subset_ball (by linarith only [hn',hr'])
  obtain ⟨g,hg⟩ := Stiffness.Decouple.exists_observe hX
  have h := Stiffness.Window.dependsOn_resample betaChi hsub g
  rw [hg] at h
  intro σ τ he
  exact congrArg (· / DX ν X (width 1 n)) (h fun i hi =>
    he i (mem_ball.mpr (by linarith only [hn',(norm_wall
      (show i ∈ wall (ball ((n:ℝ)/16)) from hi)).2])))

theorem stage_source (ν : Bond.State) (n : ℕ) (X : Bond.Observable) :
    predicted ν (width 1 n) (stage ν n X) = source ν n X := by
  let F : Bond.Observable := ⟨_,continuous_resample betaChi (ball ((n:ℝ)/16)) X⟩
  have he : stage ν n X = (DX ν X (width 1 n))⁻¹ • F := by
    apply ContinuousMap.ext
    intro σ
    exact div_eq_inv_mul _ _
  have ht : (n:ℝ)/16 ≤ width 1 n := by
    unfold width
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [he,predicted_smul,show predicted ν (width 1 n) F =
    predicted ν (width 1 n) X from nested ht _]
  rfl

theorem stage_moment (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hu : ρ < 3) (hK : 0 < K) (hM : 0 < M) :
    ∃ b L : ℕ, 1 ≤ b ∧ 0 < L ∧ ∃ C > (0:ℝ),
      ∀ r n : ℕ, b ≤ r → L*r ≤ n → ∀ X : Bond.Observable,
        Active ν ρ K M r n X → (∫ σ, |stage ν n X σ|^4 ∂ν.toMeasure) ≤ C := by
  obtain ⟨b,L,hb,hL,C,hC,hh⟩ := History.Moment.local_fourth hν hρ hu hK
  refine ⟨b,L,hb,hL,M^4*C,by positivity,?_⟩
  intro r n hr hn X ha
  have he (σ) : |stage ν n X σ|^4 =
      M^4 * |resample betaChi (ball ((n:ℝ)/16)) X σ / (M * DX ν X (width 1 n))|^4 := by
    rw [← mul_pow,← abs_of_pos hM,← abs_mul]
    congr 2
    rw [abs_of_pos hM,← mul_div_assoc,mul_div_mul_left _ _ hM.ne']
    rfl
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (hh r n hr hn X ha.localize ha.envelope M hM ha.base ha.retain) (by positivity)

variable {u s : ℕ → ℕ} {l : Filter ℕ} {Y : ℕ → Bond.Observable}

theorem stage_approximation (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hu : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto s l atTop) (hm : ∀ L : ℕ, ∀ᶠ i in l, L*s i ≤ u i)
    (ha : ∀ᶠ i in l, Active ν ρ K M (s i) (u i) (Y i)) :
    Approximation ν u l (fun i => stage ν (u i) (Y i)) := by
  obtain ⟨b,L,hb,_,C,_,hc⟩ := stage_moment hν hρ hu hK hM
  intro d hd
  let A := (Real.sqrt |C| + 1)/d
  have hA : 0 < A := by unfold A; positivity
  have hC : C ≤ d^2*A^2 := by
    rw [← mul_pow,show d*A = Real.sqrt |C| + 1 by unfold A; field_simp]
    exact (le_abs_self _).trans ((Real.sq_sqrt (abs_nonneg C)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right zero_le_one) 2))
  refine ⟨A,hA,fun i => unitClip A (stage ν (u i) (Y i)),?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop b),hm 64,hm L,ha] with i hi hr hl hx
  have hs := stage_local (ν := ν) (by omega : 64 ≤ u i) hr hx.localize
  refine ⟨unitClip_test hA _,?_,le_of_sq_le_sq ?_ hd.le⟩
  · intro σ τ he
    exact congrArg (fun z => Trim.clip A z / A) (hs he)
  exact (unitClip_error hA _ ν).trans ((div_le_iff₀ (sq_pos_of_pos hA)).mpr
    ((hc _ _ hi hl _ hx).trans hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable
end
