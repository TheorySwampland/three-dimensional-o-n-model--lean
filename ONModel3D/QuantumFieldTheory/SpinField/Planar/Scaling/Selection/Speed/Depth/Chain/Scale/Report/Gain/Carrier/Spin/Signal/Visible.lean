module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal.Observe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Matching the observations on the input columns suffices.
Their eigenvalue identities propagate the match to every lag, and
the finite visibility criterion applies to bounded pasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Filter Finset MeasureTheory Reference Contact
open Critical NonGaussian
open Recursion (Columns Visible testRows)
open Selection.Meet.Reading (Hilbert)
open Selection.Letter.Packet.Field (Model)
open Selection.Letter.Packet.Field.Low (Observation Outer)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Lowest)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {m : ℕ} {Δ d : ℝ} {v : Model Q Δ m A} {z : space Q Δ}
    {I : Type} [Fintype I] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {κ c C t γ : ℝ}
local notation "P" => Carrier.advance v.homogeneous (model_positive v) v.fixed

variable {U : (I → ℝ) →ₗ[ℝ] Hilbert v.q} {M : ℕ → (I → ℝ) →L[ℝ] (I → ℝ)}
    {T : H →L[ℝ] H} {f : (I → ℝ) →L[ℝ] H} {X : ℕ → (I → ℝ) →L[ℝ] H}

omit [Fintype I] in
theorem propagate {o : Observation v d z} (hz : Lowest z)
    {u : H →L[ℝ] ℝ} {b : ℝ}
    (hr : ∀ y, u (T y) = Observation.factor m d * u y)
    (ho : ∀ x, Observes o (U x) (b*u (f x)))
    (hzero : X 0 = T.comp f) (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l)))
    (n : ℕ) (x : (I → ℝ)) :
    Observes o (stationaryKernel P U M n x) (b*u (X n x)) := by
  induction n with
  | zero =>
    rw [kernel_zero,hzero,ContinuousLinearMap.comp_apply,hr,mul_left_comm]
    exact (ho x).step hz
  | succ n ih =>
    rw [kernel_succ,hstep,ContinuousLinearMap.comp_apply,_root_.sub_apply,
      ContinuousLinearMap.comp_apply,hr,map_sub u,mul_left_comm,mul_sub b]
    exact (ih.sub (ho _)).step hz

variable {J : Type*} {u : J → H →L[ℝ] ℝ} {a : J → ℝ}

def Corresponds (v : Model Q Δ m A) (U : (I → ℝ) →ₗ[ℝ] Hilbert v.q)
    (f : (I → ℝ) →L[ℝ] H) (u : J → H →L[ℝ] ℝ) (a : J → ℝ) : Prop :=
  ∀ i, ∃ d : ℝ, ∃ z : space Q Δ, ∃ o : Observation v d z, ∃ b : ℝ,
    b ≠ 0 ∧ d ≤ 3 ∧ z ∈ fixedEigen v.system v.orthogonal d ∧ Lowest z ∧
    a i = Observation.factor m d ∧ ∀ x, Observes o (U x) (b*u i (f x))

theorem visible [CompleteSpace H] [Fintype J] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hκ : 0 < κ) (hq : Lower v.q κ)
    (hu : ∀ x, U x ∈ symmetricSubspace v)
    (hL : ColumnBounds (model_positive v) (stationaryKernel P U M))
    (hm : Corresponds v U f u a) (h : Columns T u a t)
    (hγ₀ : 0 ≤ γ) (hγ : t*Real.exp γ < 1) (ha : ∀ i, 1 ≤ a i) (hc : γ < c)
    (hX : ∀ l, ‖X l‖ ≤ C*Real.exp (-(c*l))) {R : H →L[ℝ] (I → ℝ)}
    (hM : ∀ l, M l = R.comp (X l)) (hzero : X 0 = T.comp f)
    (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (M l))) :
    ∃ j : Finset (Probe.Index A),
      Visible M (testRows (panel (model_positive v) v.homogeneous (stationaryKernel P U M)) j) γ := by
  refine h.visible hγ₀ hγ ha hc hX hM hzero hstep
    (fun j => row_summable hκ hq v.homogeneous j hL) ?_
  intro w hw hzero' i
  obtain ⟨d,z,o,b,hb,hd,hz,hl,ha',ho⟩ := hm i
  have hr (y) := (h.read i y).trans (congrArg (· * u i y) ha')
  have hs := silent hν hS hp hQ he hd hz o hκ hq hL (fun n => kernel_symmetric v hu M n)
    w hw hzero' (fun n => propagate hl hr ho hzero hstep n (w n))
  obtain ⟨B,hB⟩ := hw
  have hge : Summable fun n : ℕ => Real.exp (-(c*n)) := by
    simpa only [pow_zero,one_mul,neg_mul] using
      Real.summable_pow_mul_exp_neg_nat_mul 0 (hγ₀.trans_lt hc)
  have hy : Summable fun n => X n (w n) := by
    refine Summable.of_norm_bounded ((hge.mul_left C).mul_right B) fun n => ?_
    exact ((X n).le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hX _) ((norm_nonneg (w n)).trans (hB n))))
  have heq := tendsto_nhds_unique (((u i).hasSum hy.hasSum).mul_left b).tendsto_sum_nat hs
  exact (mul_eq_zero.mp heq).resolve_left hb

theorem visible_in_basis [CompleteSpace H] [Fintype J] {E₀ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] (b : E₀ ≃L[ℝ] (I → ℝ))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hκ : 0 < κ) (hq : Lower v.q κ)
    (hu : ∀ x, U x ∈ symmetricSubspace v)
    {f : E₀ →L[ℝ] H} {R : H →L[ℝ] E₀} {X : ℕ → E₀ →L[ℝ] H}
    (hL : ColumnBounds (model_positive v) (stationaryKernel P U M))
    (hm : Corresponds v U (f.comp b.symm.toContinuousLinearMap) u a) (h : Columns T u a t)
    (hγ₀ : 0 ≤ γ) (hγ : t*Real.exp γ < 1) (ha : ∀ i, 1 ≤ a i)
    {ρ : ℝ} (hρ : 0 < ρ) (hs : ρ*Real.exp γ < 1)
    (hX : ∀ l, ‖X l‖ ≤ C*ρ^l) (hM : M = Recursion.inBasis b (fun l => R.comp (X l)))
    (hzero : X 0 = T.comp f)
    (hstep : ∀ l, X (l+1) = T.comp (X l-f.comp (R.comp (X l)))) :
    ∃ j : Finset (Probe.Index A),
      Visible M (testRows (panel (model_positive v) v.homogeneous (stationaryKernel P U M)) j) γ := by
  have hc : γ < -Real.log ρ := by
    have h₁ := Real.log_lt_log (mul_pos hρ (Real.exp_pos γ)) hs
    rw [Real.log_one,Real.log_mul hρ.ne' (Real.exp_pos γ).ne',Real.log_exp] at h₁
    linarith only [h₁]
  subst M
  let Y (n : ℕ) := (X n).comp b.symm.toContinuousLinearMap
  have hy (n) : ‖Y n‖ ≤ C * ‖b.symm.toContinuousLinearMap‖ * Real.exp (-(-Real.log ρ*n)) := by
    refine ((X n).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_right (hX n) (norm_nonneg _)).trans_eq ?_)
    rw [show -(-Real.log ρ*(n:ℝ)) = n*Real.log ρ by ring,Real.exp_natCast_mul,Real.exp_log hρ]
    ring
  refine visible hν hS hp hQ he hκ hq hu hL hm h hγ₀ hγ ha hc hy
    (R := b.toContinuousLinearMap.comp R) (fun _ => ?_) ?_ ?_
  · rfl
  · unfold Y
    rw [hzero]
    rfl
  intro n
  refine ContinuousLinearMap.ext fun x => ?_
  change X (n+1) (b.symm x) = T (X n (b.symm x) - f (b.symm (b (R (X n (b.symm x))))))
  rw [ContinuousLinearEquiv.symm_apply_apply,hstep]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
