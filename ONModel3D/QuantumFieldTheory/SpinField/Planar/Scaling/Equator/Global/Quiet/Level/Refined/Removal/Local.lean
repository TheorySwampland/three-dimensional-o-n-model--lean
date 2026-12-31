module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Removal.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the local square moment with the fixed disk preparation
for the very same cutoff. Both estimates are uniform over centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal

open Critical Filter MeasureTheory Real Metric Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Shade (amount amount_pos limit limit_pos rest Bounds)
open Cylinder (center)
open scoped Topology Pointwise ComplexOrder InnerProductSpace

variable {Δ A q t s : ℝ} {w p : ℂ}

variable {Q : FieldLaw 2} {c : ℝ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x y : H}
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {C B D : ℝ}

theorem square {N : VonNeumannAlgebra H} (h : Quarter.Square N Ω x C)
    (hc : 0 ≤ C) (hl : C ≤ D) : Quarter.Square N Ω x D := by
  intro a ha hp hn
  have hi : 0 ≤ (UniqueCFT.Entropy.PulseWord.Algebra.expect Ω a).re := by
    rw [UniqueCFT.Entropy.PulseWord.Algebra.expect_apply,← inner_conj_symm,Complex.conj_re]
    exact ((ContinuousLinearMap.isPositive_iff_complex a).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hp) Ω).2
  exact (h _ ha hp hn).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hl 2) hi)

theorem localize (ht : 0 < t) (h : Order Δ q) (hs : 0 < s) (hs' : s ≤ 1)
    (hc : 0 ≤ C) (hl : C ≤ D) (hb : 0 ≤ B)
    (hv : Quarter.Control (M (ball (t • p) (radius t s))) Ω x y C (B*(radius t s)^(2*Δ))) :
    Decay.Local (placed M t) Ω x y p D (B*(t*100)^(2*Δ)) q s := by
  have he : placed M t (ball p (100*s)) = M (ball (t • p) (radius t s)) := by
    change M (t • ball p (100*s)) = _
    rw [smul_ball ht.ne',Real.norm_of_nonneg ht.le,radius]
  unfold Decay.Local
  rw [he]
  refine ⟨square hv.plus hc hl,square hv.minus hc hl,fun a ha hn => (hv.both a ha hn).trans ?_⟩
  rw [radius,← mul_assoc t,mul_rpow (by positivity) hs.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hs hs' h.low.le) (by positivity)

def Pays (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ) (G : Ground H)
    (j : space Q →ₗᵢ[ℂ] H) (F : Point 2 → ℝ) (x : H) (A L : ℝ) : Prop :=
  ∀ {z : Point 2} {δ e : ℝ}, Bounds Δ A L (limit L Δ A) δ e z → 0 < e → e ≤ 1/32 →
    Noise.cost (limit L Δ A)*e ≤ 1/2 → ∀ {Y : Lp ℝ 2 Q.toMeasure},
    DensityReads hu (future.indicator (rest F z δ)) Y →
    ∀ hy : MemLp (fun w => exp (Y w)) 2 Q.toMeasure,
    Scaled.Paid (planeNet G.net (ball 0 L)) G.vacuum x (j (fieldSource hy)) e (Scaled.fee L Δ A)

theorem exterior (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hq : Order Δ q) (h : Upper (3-Δ) A F) (hA : 0 < A) (ht : 0 < t)
    (ha : Supply.Available hu G j A (t*6)) (hp : Pays hu G j F x A (t*10)) :
    ∃ C B, 0 ≤ C ∧ 0 ≤ B ∧ Decay.Exterior (placed (planeNet G.net) t) G.vacuum x C B q := by
  obtain ⟨C,B,hC,hB,hb⟩ := ha
  let D := max C (Scaled.fee (t*10) Δ A)
  refine ⟨D,B*(t*100)^(2*Δ),hC.trans (le_max_left ..),by positivity,?_⟩
  filter_upwards [order hq hΔ.2 hA ht] with s hs p hP
  obtain ⟨hs,hs',hR,h₁,h₂,h₃⟩ := hs
  have hw : ‖t • p‖ ≤ t*6 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hP).le ht.le
  let R := radius t s
  let z := center (t • p) R
  have k : Upper (3-Δ) A (rest F z (8*R)) := Cylinder.upper h _ _
  obtain ⟨Y,hY⟩ := k.reads hu ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hy := hY.exp_mem hΔ hg k hA
  obtain ⟨y,hx,hn,hf,hv⟩ := hb hw (show 0 < R by unfold R radius; positivity) hR k
    (Cylinder.outside F _ _) hY hy
  obtain ⟨hm,hm'⟩ := hp (h₃ _ hw) (rpow_pos_of_pos hs q) h₁ h₂ hY hy
  obtain ⟨u,hΩ,hu',hk⟩ := hf.exists_motion
  refine ⟨_,y,hx,hn,⟨u,hΩ,hu',fun _ => hk _⟩,localize ht hq hs hs' hC (le_max_left ..) hB hv,hm,?_⟩
  have he : placed (planeNet G.net) t (ball 0 10) = planeNet G.net (ball 0 (t*10)) := by
    change planeNet G.net (t • ball 0 10) = _
    rw [smul_ball ht.ne',Real.norm_of_nonneg ht.le,smul_zero]
  rw [he]
  exact hm'.mono le_rfl (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Removal
