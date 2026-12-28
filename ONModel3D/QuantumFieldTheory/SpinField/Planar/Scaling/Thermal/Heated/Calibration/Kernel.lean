module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strict
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! The least constant comparing the heated kernel to the critical
one is exactly one. This is uniform in the choice of heated limit
above the same critical law. No uniqueness at any dose is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Dose (OneArm Forest)
open Stress (position)
open Reheat (kernel)
open Anchor (mesh unit)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {q y Δ ε η : ℝ} {u : ℕ → ℕ} {P Q : FieldLaw 2} {X : Point 2}

theorem pair (P : FieldLaw 2) (hX : X ≠ 0) :
    kernel P X = 2 * Equator.Magnetic.kernel P 2 ![0,0] ![0,X] := by
  have hi : Function.Injective (![0,X] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hX.symm
  have he : (fun _ : Fin 2 => (0:Fin 2)) = ![0,0] := by funext i; fin_cases i <;> rfl
  simp only [kernel,Equator.Magnetic.kernel,ite_eq_left hi,he]
  rfl

theorem critical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : Equator.Rigid.Growth ν η) (hQ : Q ∈ clusterLaws ν S p)
    (hX : X ≠ 0) : 0 < kernel Q X := by
  rw [pair Q hX]
  erw [Equator.Rigid.radial hν hS hp hQ hX.symm]
  exact mul_pos two_pos ((hg.strict hν hS hp hQ).positive _
    (Collision.radius_pos (sub_ne_zero.mpr hX.symm)))

structure Sharp (P Q : FieldLaw 2) : Prop where
  upper : ∀ X : Point 2, X ≠ 0 → kernel P X ≤ kernel Q X
  approach : ∀ ε > (0:ℝ), ∃ X : Point 2, X ≠ 0 ∧ (1-ε) * kernel Q X ≤ kernel P X

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (h : HeatedLimit ν S p T q u Q P)

include hν hS hp hT hq h

theorem moving {k : ℕ → ℕ} (hk : StrictMono k) {d : ℕ → Site} (hX : X ≠ 0)
    (hx : Tendsto (fun i => position (mesh u h.pos (k i)) (d i)) atTop (𝓝 X)) :
    Tendsto (fun i => (unit ν S p u h.pos (k i)).val ^ 2 * twoPoint ν (d i))
      atTop (𝓝 (kernel Q X)) ∧
    Tendsto (fun i => (unit ν S p u h.pos (k i)).val ^ 2 * twoPoint (Reheat.row T q (u (k i))) (d i))
      atTop (𝓝 (kernel P X)) := by
  have ha : Vanishing (mesh u h.pos ∘ k) := (vanishing_reciprocal h.strict h.pos).subseq hk
  have hb := (Reheat.eventually_band hT hq h.strict.tendsto_atTop).mono fun _ hi => Length.in_band hi
  constructor
  · have hc : HasFieldLimit atTop (fun i => law (XY.freeState betaChi) S
        (probeUnit ν S p) (mesh u h.pos (k i))) Q := by
      rw [← free_unique hν NonGaussian.Threshold.free_at_chi]
      exact ⟨h.critical.1.comp hk.tendsto_atTop,fun n f => ⟨(h.critical.2 n f).1,
        fun i => (h.critical.2 n f).2.1 (k i),(h.critical.2 n f).2.2.comp hk.tendsto_atTop⟩⟩
    have ht := Reheat.tendsto_kernel (β := fun _ => betaChi) hν hS hp ha
      (Eventually.of_forall fun _ => ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩) hc hX hx
    exact ht.congr fun i => congrArg ((unit ν S p u h.pos (k i)).val ^ 2 * ·)
      (congrArg (fun μ => twoPoint μ (d i)) (free_unique hν NonGaussian.Threshold.free_at_chi).symm)
  exact Reheat.tendsto_kernel hν hS hp ha (hk.tendsto_atTop.eventually hb)
    ⟨h.heated.1.comp hk.tendsto_atTop,fun n f => ⟨(h.heated.2 n f).1,
      fun i => (h.heated.2 n f).2.1 (k i),(h.heated.2 n f).2.2.comp hk.tendsto_atTop⟩⟩ hX hx

theorem sharp (hy : 0 < y) (hr : Ratio T u y) (ha : OneArm ν)
    (hf : ∀ᶠ M in atTop, Forest ν T M) (hd : Scales Q Δ) (hΔ : Δ < 3/2) : Sharp P Q := by
  constructor
  · intro X hx
    have ht : Vanishing (mesh u h.pos) := vanishing_reciprocal h.strict h.pos
    obtain ⟨hl,hu⟩ := moving hν hS hp hT hq h strictMono_id
      (d := fun i => Collision.cell (mesh u h.pos i) X) hx
      ((Collision.tendsto_rounded X).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing ht))
    refine le_of_tendsto_of_tendsto hu hl ?_
    filter_upwards [Reheat.eventually_band hT hq h.strict.tendsto_atTop] with i hi
    have hle (d : Site) : twoPoint (Reheat.row T q (u i)) d ≤ twoPoint ν d := by
      rw [free_unique hν NonGaussian.Threshold.free_at_chi]
      exact PhaseDiagram.Threshold.free_twoPoint_mono (Length.in_band hi).1.le hi.2 d
    exact mul_le_mul_of_nonneg_left (hle _) (sq_nonneg _)
  intro ε hε
  obtain ⟨b,hb,hp'⟩ := points hν hS hp hT hy hr ha hf hq h hd hΔ hε
  obtain ⟨k,d,X,hk,hX,hx,he⟩ := extract hb h.strict.tendsto_atTop h.pos hp'
  obtain ⟨hl,hu⟩ := moving hν hS hp hT hq h hk hX hx
  refine ⟨X,hX,le_of_tendsto_of_tendsto (hl.const_mul (1-ε)) hu ?_⟩
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he i).le (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
end
