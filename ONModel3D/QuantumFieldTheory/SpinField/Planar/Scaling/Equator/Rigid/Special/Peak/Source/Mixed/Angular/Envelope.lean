module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Stop the wall estimate at the observation radius. Adding a
constant tail extends the growing weighted profile to all radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular

open Filter Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Current.Lattice.Sector (Rises step_prediction)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {X : Observable} {N k e n : ℕ} {C D : ℝ}

theorem envelope (h : Window N X k C e n) (hc : 0 ≤ C) (he : 1 ≤ e) (hn : e ≤ n)
    (hd : 0 ≤ D) (hp : ∀ s : ℕ, n ≤ s → prediction X s ≤ D * prediction X n) :
    ∃ w : ℕ → ℝ, Rises (k:ℝ) e w ∧ (∀ s, e ≤ s → 0 ≤ w s) ∧
      (∀ s, e ≤ s → prediction X s ≤ w s) ∧
      w n ≤ (1+D) * (C*N^k/n^k) := by
  let w (s : ℕ) := C*(N:ℝ)^k/s^k + D*prediction X n
  have hm (s : ℕ) (hs : e ≤ s) (hl : s ≤ n) : prediction X s ≤ C*(N:ℝ)^k/s^k := by
    have hv : 0 < (s:ℝ) := Nat.cast_pos.mpr (he.trans hs)
    exact (le_div_iff₀' (by positivity)).mpr (h s hs hl)
  have hv := mul_nonneg hd (prediction_nonneg X n)
  refine ⟨w,?_,fun s _ => add_nonneg (by positivity) hv,?_,?_⟩
  · intro a b ha hab
    have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (he.trans ha)
    have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr ((he.trans ha).trans hab)
    simp only [w,Real.rpow_natCast,mul_add]
    rw [mul_div_cancel₀ _ (by positivity : (a:ℝ)^k ≠ 0),
      mul_div_cancel₀ _ (by positivity : (b:ℝ)^k ≠ 0)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha'.le (Nat.cast_le.mpr hab) k) hv) _
  · intro s hs
    rcases le_total s n with hsn|hsn
    · exact (hm s hs hsn).trans (le_add_of_nonneg_right hv)
    exact (hp s hsn).trans (le_add_of_nonneg_left (by positivity))
  rw [add_mul,one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hm n hn le_rfl) hd) _

theorem step_bound (ht : Current.BoundedTwist) (k : ℕ) (hc : 0 < C) :
    ∃ G > (0:ℝ), ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n in atTop,
      ∀ {N e : ℕ} {X : Observable}, IsBoundedObservable X →
        DependsOn X (box e : Set Site) → 1 ≤ e → c*e ≤ n → Window N X k C e n →
        ∀ v ∈ box e, prediction (shift v X - X) n ≤
          G * (e:ℝ)/n * ((N:ℝ)/n)^k := by
  obtain ⟨D,hD,hd⟩ := predictionComparison ht
  obtain ⟨A,hA,c,he,hp⟩ := step_prediction NonGaussian.Threshold.free_at_chi ht 1
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  refine ⟨A*((1+D)*C),by positivity,c,he,?_⟩
  filter_upwards [hd] with n hn N e X hX hx he' hs hw v hv
  have hl : e ≤ n := (Nat.le_mul_of_pos_left _ he).trans hs
  obtain ⟨w,hw₁,hw₂,hw₃,hw₄⟩ := envelope hw hc.le he' hl hD.le
    (hn X hX (dependsOn_box_mono hl hx))
  have hz := hp X e e v w hX hx he' hv hw₁ hw₂ hw₃ n (by simpa using hs)
  rw [max_self,pow_one] at hz
  refine hz.trans ((mul_le_mul_of_nonneg_left hw₄ (by positivity)).trans_eq ?_)
  rw [div_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angular
end
