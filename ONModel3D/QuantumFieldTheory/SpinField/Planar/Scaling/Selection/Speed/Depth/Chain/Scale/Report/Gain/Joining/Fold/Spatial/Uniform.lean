module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Induct over coefficients before choosing the spatial scale. This separates the
loss of moments from changes in the length and start of the time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

open Filter

variable {X : Type} [NormedAddCommGroup X]
    {l : Filter ℕ} {T : ℕ → ℕ} {u : ℕ → ℕ → Letters A} {W : ℕ → X → ℕ → ℕ → Rule A}
    {G : ℕ → ℕ → Test A N} {d t z L : ℕ} {γ : ℝ}

set_option maxHeartbeats 900000 in
theorem Regular.localized (h : Regular l T u W) (k : ℕ) : Localized l T u W k := by
  induction k with
  | zero =>
    intro r L _ _
    refine ⟨2,0,0,le_rfl,1,one_pos,fun _ _ => ⟨1,le_rfl,Filter.Eventually.of_forall ?_⟩⟩
    intro s x hx z t N n hn hz ht hN G D hD hg hG i hi d hd
    omega
  | succ k ih =>
    intro r L hr hL
    obtain ⟨R,a,P,hR,c,hc,hp⟩ := h k r hr
    obtain ⟨J,b,Q,hJ,e,he,hq⟩ := ih R (finer L P) hR (finer_pos hL P)
    let c' := min e (c/(2*L))
    have hc' : 0 < c' := lt_min he (by positivity)
    refine ⟨max J (2*r),2+a*2+b,Q+finer L P+4*L,
      hJ.trans (le_max_left ..),c',hc',fun γ hγ => ?_⟩
    have ht' : 0 < γ/3 := by positivity
    obtain ⟨B,hB,hp⟩ := hp _ ht'
    obtain ⟨C,hC,hq⟩ := hq _ ht'
    have hA : 1 ≤ 3*(1+(k:ℝ))*B^2*C :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (le_add_of_nonneg_right
          (Nat.cast_nonneg _))) (one_le_pow₀ hB)) hC
    refine ⟨_,hA,?_⟩
    filter_upwards [hp,hq] with s hs hu x hx z t N n hn hz ht hN G D hD hg hG
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := geometry hL hN
    have hB' := one_bill hB ht'.le a (T s) N
    have hC' := one_bill hC ht'.le b (T s) N
    have hD' := le_mul_of_one_le_left hD hC'
    have hlow := hu x hx hn hz ht h₁ hD
      (hg.mono (Nat.le_succ k) (le_max_left ..)) hG
    have he' : exp (-(e*N)) ≤ exp (-(c'*N)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (min_le_left ..) (Nat.cast_nonneg _)))
    have hp' (i : ℕ) (hi : i < t) :=
      (hs x hx (z+i) (by omega) h₅ (Nat.div_le_self _ _) h₃ h₆).weaken
        (zero_le_one.trans hB') (divided hL h₄ hc (show c' ≤ c/(2*L) from min_le_right ..))
    rw [← bill_eq, mul_assoc]
    exact prefix_succ (hD.trans hD') hB' (exp_pos _).le (by omega) ht le_rfl
      (fun d hd => hg.first (Nat.lt_succ_of_le hd) (le_max_right ..) hD' _ h₂) hG
      (fun i hi => (hp' i hi).diagonal)
      (fun i hi => (hp' i hi).other) (hlow.weaken (hD.trans hD') he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
