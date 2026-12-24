module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Side
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Approximable

/-! The mean squares of the plane predictions of currents and spin fields converge,
continuity/orbit-score.md, (6) and section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory QFTInfra.Foundation
open Joint (Compact Test compFlip div dot cur spin jointField spinField covariance HasSystems
  HasSpinPair)
open Markov (level lower mirror reindex given)
open CenterPlane (observed observed_le)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale newtonPair newtonPair_symm)
open QuantumFieldTheory.SpinField.OrderedPhase.Wick (Normal)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β κ c m a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {z y : SpinSpace N}

theorem covariance_spin (κ c m a : ℝ) (f g : RealTest) :
    covariance κ c m a (spin f) (spin g) = a * newtonPair f g := by
  have h0 : Joint.currentPart (spin f) = 0 := Joint.currentPart_spin f
  have h1 : Joint.currentPart (spin g) = 0 := Joint.currentPart_spin g
  have h2 : div (0 : Fin 3 → RealTest) = 0 := map_zero Joint.divLinear
  have h3 (g : RealTest) : newtonPair (0 : RealTest) g = 0 := by simp [newtonPair]
  have h4 : dot (0 : Fin 3 → RealTest) 0 = 0 := by simp [dot]
  simp only [covariance, h0, h1, h2, h3, h4, Joint.spin_none]
  ring

theorem flip_spin (f : RealTest) : Joint.flip (.axis 0) (spin f) = spin (mirrorTest f) := by
  funext i
  cases i with
  | none => rfl
  | some i =>
    ext p
    rw [Joint.flip_some_apply]
    simp

theorem below_cur {u : Fin 3 → RealTest} {d : ℝ} (hu : ∀ i, IsBelow d (u i)) (i : Option (Fin 3)) :
    IsBelow d (cur u i) := by
  cases i with
  | none => exact fun _ _ => rfl
  | some i => exact hu i

theorem below_spin {f : RealTest} {d : ℝ} (hf : IsBelow d f) (i : Option (Fin 3)) :
    IsBelow d (spin f i) := by
  cases i with
  | none => simpa using hf
  | some i =>
    rw [Joint.spin_some]
    exact fun _ _ => rfl

theorem compact_cur {u : Fin 3 → RealTest} (hu : Compact u) : Compact (cur u) := fun i => by
  cases i with
  | none => exact HasCompactSupport.zero
  | some i => exact hu i

theorem dot_mirror_left {u : Fin 3 → RealTest} {d : ℝ} (hd : d < 0) (hu : ∀ i, IsBelow d (u i)) :
    dot (mirrorField u) u = 0 := by
  refine Joint.System.dot_zero_of_disjoint fun i p => ?_
  rcases le_or_gt (p 0) d with h | h
  · have h1 := hu i (back p) (by rw [back_zero]; linarith)
    change turnSign i * u i (back p) * _ = 0
    rw [h1, mul_zero, zero_mul]
  · rw [hu i p h, mul_zero]

section Limit

variable (hβ : 0 < β) (hν : IsPhase β ν) (hT : T.adjoint = -T) (hS : HasSystems β ν T y κ c m)
  (ha : HasSpinPair ν y a)
include hβ hν hT hS ha

/-- The mean square of the prediction of a current on the left side. -/
theorem tendsto_plain_current {u : Fin 3 → RealTest} (hu : Compact u) {d : ℝ} (hd : d < 0)
    (hl : ∀ i, IsBelow d (u i)) :
    Tendsto (fun r => ∫ σ, plain ν (jointField β T (magnetization ν) y r (cur u)) σ ^ 2 ∂ν.toMeasure)
      atTop (𝓝 ((c - κ) * newtonPair (div u) (mirrorTest (div u)))) := by
  have h := hS.tendsto_pair ha (compact_cur (compact_mirrorField hu)) (compact_cur hu)
  rw [covariance_cur, dot_mirror_left hd hl, div_mirrorField, mul_zero, zero_add,
    newtonPair_symm] at h
  refine h.congr fun r => ?_
  have hc := Joint.continuous_jointField (β := β) (T := T) (magnetization ν) y r (cur u)
  have hd' := dependsOn_joint_lower (N := N) (β := β) (z := magnetization ν) (y := y) hT r hd
    (below_cur hl)
  simp only [sq, integral_plain_mul hβ hν hc hc hd' hd', joint_reindex hT, flip_cur]

/-- The mean square distance between the prediction of a spin field on the left side
and a spin field on the right side. -/
theorem tendsto_plain_spin {f k : RealTest} (hf : HasCompactSupport (⇑f))
    (hk : HasCompactSupport (⇑k)) {d d' : ℝ} (hd : d < 0) (hd' : d' < 0) (hfl : IsBelow d f)
    (hkl : IsBelow d' (mirrorTest k)) :
    Tendsto (fun r => ∫ σ, (plain ν (spinField (magnetization ν) y r f) σ -
      spinField (magnetization ν) y r k σ) ^ 2 ∂ν.toMeasure) atTop
        (𝓝 (a * (newtonPair f (mirrorTest f) - 2 * newtonPair f k + newtonPair k k))) := by
  have pair {f g : RealTest} (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
      Tendsto (fun r => ∫ σ, spinField (magnetization ν) y r f σ * spinField (magnetization ν) y r g σ
        ∂ν.toMeasure) atTop (𝓝 (a * newtonPair f g)) := by
    have h := hS.tendsto_pair ha (Joint.compact_spin hf) (Joint.compact_spin hg)
    rw [covariance_spin] at h
    simpa only [Joint.jointField_spin] using h
  have h1 := ((pair (compact_mirrorTest hf) hf).sub ((pair hf hk).const_mul 2)).add (pair hk hk)
  rw [newtonPair_symm (mirrorTest f)] at h1
  have e0 : a * (newtonPair f (mirrorTest f) - 2 * newtonPair f k + newtonPair k k) =
      a * newtonPair f (mirrorTest f) - 2 * (a * newtonPair f k) + a * newtonPair k k := by ring
  rw [e0]
  refine h1.congr fun r => ?_
  let Φ (g : RealTest) : SpinConfiguration N → ℝ := spinField (magnetization ν) y r g
  have hc (g : RealTest) : Continuous (Φ g) := Joint.continuous_spinField _ _ r g
  have hlow {g : RealTest} {d : ℝ} (hd : d < 0) (hg : IsBelow d g) : DependsOn (Φ g) (lower 0 0) := by
    have h := dependsOn_joint_lower (N := N) (β := β) (z := magnetization ν) (y := y) hT r hd
      (below_spin hg)
    rwa [show jointField β T (magnetization ν) y r (spin g) = Φ g from
      funext fun σ => congrFun (Joint.jointField_spin _ r g) σ] at h
  have hθ (g : RealTest) (σ : SpinConfiguration N) : Φ g (reindex (mirror 0 0) σ) = Φ (mirrorTest g) σ := by
    have h := joint_reindex (N := N) (β := β) (z := magnetization ν) (y := y) hT r (spin g) σ
    rw [flip_spin] at h
    simpa only [Joint.jointField_spin] using h
  have e1 := integral_plain_mul hβ hν (hc f) (hc f) (hlow hd hfl) (hlow hd hfl)
  have e2 := integral_plain_reindex hβ hν (hc f) (hc (mirrorTest k)) (hlow hd hfl) (hlow hd' hkl)
  simp only [hθ, mirrorTest_mirrorTest] at e1 e2
  have hb : ∃ c, ∀ σ, |plain ν (Φ f) σ| ≤ c := (exists_bound (hc f)).imp fun c h => abs_cond_le h.2
  have hm : Measurable (plain ν (Φ f)) := (measurable_cond (hc f)).mono (observed_le N _) le_rfl
  have i1 : Integrable (fun σ => plain ν (Φ f) σ * plain ν (Φ f) σ) ν.toMeasure := by
    obtain ⟨c, hc⟩ := bounded_mul hb hb
    exact integrable_bounded (hm.mul hm) hc
  have i2 : Integrable (fun σ => plain ν (Φ f) σ * Φ k σ) ν.toMeasure := by
    obtain ⟨c, hc'⟩ := bounded_mul hb ((exists_bound (hc k)).imp fun c h => h.2)
    exact integrable_bounded (hm.mul (hc k).measurable) hc'
  have i3 : Integrable (fun σ => Φ k σ * Φ k σ) ν.toMeasure :=
    Turn.integrable_continuous ((hc k).mul (hc k))
  have e3 : ∫ σ, (plain ν (Φ f) σ - Φ k σ) ^ 2 ∂ν.toMeasure =
      ∫ σ, (plain ν (Φ f) σ * plain ν (Φ f) σ - 2 * (plain ν (Φ f) σ * Φ k σ) + Φ k σ * Φ k σ)
        ∂ν.toMeasure := integral_congr_ae (.of_forall fun σ => by ring)
  change _ = ∫ σ, (plain ν (Φ f) σ - Φ k σ) ^ 2 ∂ν.toMeasure
  have i4 : Integrable (fun σ => plain ν (Φ f) σ * plain ν (Φ f) σ -
      2 * (plain ν (Φ f) σ * Φ k σ)) ν.toMeasure := i1.sub (i2.const_mul 2)
  rw [e3, integral_add i4 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, e1, e2]

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
