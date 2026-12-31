module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Secant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A power price at every fixed physical radius gives one uniform
power envelope on each fixed compact interval of positive radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X : ℕ → Observable} {k : ℕ} {a d C : ℝ}

def Window (N : ℕ) (X : Observable) (k : ℕ) (C : ℝ) (e n : ℕ) : Prop :=
  ∀ s : ℕ, e ≤ s → s ≤ n → (s:ℝ)^k * prediction X s ≤ C * N^k

theorem windows (ht : Current.BoundedTwist) (hn : Tendsto N u atTop)
    (h : PowerPrice u N X k) :
    ∃ C > (0:ℝ), ∀ a > (0:ℝ), ∀ d > (0:ℝ), ∀ᶠ i in u,
      Window (N i) (X i) k C ⌊a*N i⌋₊ ⌊d*N i⌋₊ := by
  obtain ⟨B,hB,hp⟩ := h
  obtain ⟨D,hD,hd⟩ := predictionComparison ht
  let M := 2^k*(D*B)
  have one (b : ℝ) (hb : 0 < b) :
      ∀ᶠ i in u, Window (N i) (X i) k M ⌊b*N i⌋₊ ⌊(2*b)*N i⌋₊ := by
    filter_upwards [hp b hb, ((Gap.fraction_grows tendsto_id hb).comp hn).eventually hd]
      with i hi hj s he hs
    have hw : (s:ℝ) ≤ (2*b)*N i := (Nat.cast_le.mpr hs).trans (Nat.floor_le (by positivity))
    have h₀ := (hj _ hi.1 hi.2.1 s he).trans (mul_le_mul_of_nonneg_left hi.2.2 hD.le)
    refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg s) hw k) h₀
      (prediction_nonneg _ _) (by positivity)).trans_eq ?_
    unfold M
    rw [mul_pow,mul_pow]
    field_simp
  refine ⟨M,by unfold M; positivity,?_⟩
  intro a ha d _
  have many (n : ℕ) :
      ∀ᶠ i in u, Window (N i) (X i) k M ⌊a*N i⌋₊ ⌊(2^n*a)*N i⌋₊ := by
    induction n with
    | zero =>
      filter_upwards [one a ha] with i hi s he hs
      exact hi s he (hs.trans (Nat.floor_mono
        (mul_le_mul_of_nonneg_right (by simp; linarith) (Nat.cast_nonneg _))))
    | succ n ih =>
      filter_upwards [ih,one (2^n*a) (by positivity)] with i hi hj s he hs
      rcases le_total s ⌊(2^n*a)*N i⌋₊ with hs'|hs'
      · exact hi s he hs'
      exact hj s hs' (by rw [pow_succ',mul_assoc (2:ℝ)] at hs; exact hs)
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (d/a) (by norm_num : (1:ℝ)<2)
  filter_upwards [many n] with i hi s he hs
  exact hi s he (hs.trans (Nat.floor_mono
    (mul_le_mul_of_nonneg_right ((div_lt_iff₀ ha).mp hn').le (Nat.cast_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
