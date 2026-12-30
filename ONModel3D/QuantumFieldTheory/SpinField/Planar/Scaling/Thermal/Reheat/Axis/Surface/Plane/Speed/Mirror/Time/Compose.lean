module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Span
import Mathlib.Tactic.Ring

/-! Compose separated thermal spans. Products with the reflected
reading have norm at most one at every composition depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open Recovery.Plane (face face_le)
open Recovery.Plane.Sheet.Mirror.Time (Bounded bounded_memLp readLp readLp_ae project
  translate translate_read translate_upper translate_lower project_inner project_ext
  project_test project_one readLp_inner future_at_zero read_future_after)

open Recovery.Plane.Sheet.Mirror (half reflection)
open Recovery.Plane.Sheet.Mirror.Time (translated_measurable translated_bounded
  translate_add translate_zero observe_congr translate_side shift_reflection)
local notation "Read" => Recovery.Plane.Sheet.Mirror.Time.observe

variable {β : Band}
local notation "ρ" => (XY.freeState β)
local notation "μ" => ProbabilityMeasure.toMeasure (XY.freeState β)

variable
  {A B : Whole β →L[ℂ] Whole β} {n m : ℕ}

def Span.comp (a : Span β n A) (b : Span β m B) {k : ℕ} (hk : 0 < k) :
    Span β (n+2*k+m) (A * step β ^ k * B) where
  value σ := a.value σ * translate (n+2*k:ℕ) b.value σ
  measurable := by
    refine (a.measurable.mono (observed_mono ?_) le_rfl).mul ?_
    · intro x hx
      change 0 ≤ x 0 ∧ x 0 ≤ (n:ℤ)+1 at hx
      change 0 ≤ x 0 ∧ x 0 ≤ ((n+2*k+m:ℕ):ℤ)+1
      omega
    · apply translate_read _ b.measurable
      intro x hx
      change 0 ≤ x 0 ∧ x 0 ≤ (m:ℤ)+1 at hx
      change 0 ≤ ((Pi.single 0 ((n+2*k:ℕ):ℤ) : Site)+x) 0 ∧
        ((Pi.single 0 ((n+2*k:ℕ):ℤ) : Site)+x) 0 ≤ ((n+2*k+m:ℕ):ℤ)+1
      simp only [Pi.add_apply,Pi.single_eq_same]
      omega
  bounded := a.bounded.mul (translated_bounded _ b.bounded)
  inserts := by
    intro V hV hb
    let p := n+2*k
    let w := translate (-(p:ℤ)) V
    let G := fun σ => b.value σ * w σ
    let L := translate p G
    have hw : Measurable[observed 2 (upper 0 ((m:ℤ)+1))] w := by
      have h := translate_upper hV (-(p:ℤ))
      rw [show -(p:ℤ)+(((n+2*k+m:ℕ):ℤ)+1) = (m:ℤ)+1 by omega] at h
      exact h
    have hwb : Bounded w := translated_bounded _ hb
    have hG : Measurable[observed 2 (upper 0 0)] G := by
      apply b.future.mul (hw.mono (observed_mono ?_) le_rfl)
      intro x hx
      change (m:ℤ)+1 ≤ x 0 at hx
      change 0 ≤ x 0
      omega
    have hGb : Bounded G := b.bounded.mul hwb
    have hL : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] L := by
      apply (translate_upper hG p).mono (observed_mono ?_) le_rfl
      intro x hx
      change (p:ℤ)+0 ≤ x 0 at hx
      change (n:ℤ)+1 ≤ x 0
      omega
    have hLb : Bounded L := translated_bounded _ hGb
    have hGw : Measurable G := hG.mono (observed_le 2 _) le_rfl
    have hMw : Measurable w := hw.mono (observed_le 2 _) le_rfl
    have hML : Measurable L := hL.mono (observed_le 2 _) le_rfl
    have hMV : Measurable V := hV.mono (observed_le 2 _) le_rfl
    have eW : translate p w = V := by
      dsimp only [w]
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add,add_neg_cancel,Recovery.Plane.Sheet.Mirror.Time.translate_zero]
    have eL : (fun σ => a.value σ * translate p b.value σ * V σ) = fun σ => a.value σ * L σ := by
      funext σ
      change _ = a.value σ * (translate p b.value σ * translate p w σ)
      rw [eW,mul_assoc]
    have eG : translate (-(n:ℤ)) L = translate (2*k:ℕ) G := by
      dsimp only [L]
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add,show -(n:ℤ)+(p:ℤ) = ((2*k:ℕ):ℤ) by omega]
    have eV : translate (-(m:ℤ)) w = translate (-((n+2*k+m:ℕ):ℤ)) V := by
      dsimp only [w]
      rw [Recovery.Plane.Sheet.Mirror.Time.translate_add,show -(m:ℤ)+ -(p:ℤ) = -((n+2*k+m:ℕ):ℤ) by omega]
    calc
      _ = Read ρ (fun σ => a.value σ * L σ) _ (a.bounded.mul hLb) :=
        observe_congr eL _ _ _ _
      _ = A (Read ρ (translate (-(n:ℤ)) L) (translated_measurable _ hML) (translated_bounded _ hLb)) :=
        a.inserts L hL hLb
      _ = A (Read ρ (translate (2*k:ℕ) G) (translated_measurable _ hGw) (translated_bounded _ hGb)) :=
        congrArg A (observe_congr eG _ _ _ _)
      _ = A ((step β ^ k) (Read ρ G hGw hGb)) := congrArg A (observe_step β k hG hGb)
      _ = A ((step β ^ k) (B (Read ρ (translate (-(m:ℤ)) w)
          (translated_measurable _ hMw) (translated_bounded _ hwb)))) :=
        congrArg (fun x => A ((step β ^ k) x)) (b.inserts w hw hwb)
      _ = _ := congrArg (fun x => A ((step β ^ k) (B x)))
        (observe_congr eV _ (translated_measurable _ hMV) _ (translated_bounded _ hb))

theorem Span.comp_value (a : Span β n A) (b : Span β m B) {k : ℕ} (hk : 0 < k) :
    (a.comp b hk).value = fun σ => a.value σ * translate (n+2*k:ℕ) b.value σ := rfl

variable {b : Bool} {j : Fin 3} {c : ℤ}

structure TestedSpan (β : Band) (b : Bool) (j : Fin 3) (c : ℤ) (n : ℕ)
    (A : Whole β →L[ℂ] Whole β) extends Span β n A where
  side : Measurable[observed 2 (half b j c)] value
  reflected : ∃ C : Whole β →L[ℂ] Whole β, ‖C‖ ≤ 1 ∧ ∃ Q : Span β n C,
    ∀ σ, Q.value σ = value σ * conj (value (reflection j c σ))

def Tested.toTestedSpan (a : Tested β b j c A) : TestedSpan β b j c 0 A where
  toSpan := a.toBlock.toSpan
  side := a.side
  reflected := by
    obtain ⟨C,hC,Q,hQ⟩ := a.reflected
    exact ⟨C,hC,Q.toSpan,hQ⟩

private theorem step_bound (β : Band) (k : ℕ) : ‖(step β)^k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    change ‖((step β)^k).comp (step β)‖ ≤ 1
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (step_norm β))).trans ih

private theorem comp_bound {C D : Whole β →L[ℂ] Whole β} (hC : ‖C‖ ≤ 1) (hD : ‖D‖ ≤ 1) :
    ‖C.comp D‖ ≤ 1 := ((ContinuousLinearMap.opNorm_comp_le C D).trans
      (mul_le_of_le_one_right (norm_nonneg _) hD)).trans hC

def TestedSpan.comp (hj : j ≠ 0) (a : TestedSpan β b j c n A) (d : TestedSpan β b j c m B)
    {k : ℕ} (hk : 0 < k) : TestedSpan β b j c (n+2*k+m) (A * step β ^ k * B) where
  toSpan := a.toSpan.comp d.toSpan hk
  side := a.side.mul (translate_side hj _ d.side)
  reflected := by
    obtain ⟨C,hC,Q,hQ⟩ := a.reflected
    obtain ⟨D,hD,R,hR⟩ := d.reflected
    refine ⟨C * step β ^ k * D,comp_bound (comp_bound hC (step_bound β k)) hD,Q.comp R hk,?_⟩
    intro σ
    simp only [Span.comp_value,Recovery.Plane.Sheet.Mirror.Time.translate,Function.comp_apply,hQ,hR,map_mul,shift_reflection hj]
    ring

theorem Span.integral {n : ℕ} (a : Span β n A) :
    (∫ σ, a.value σ ∂μ) = ⟪(unitVector β),A ((unitVector β))⟫ := by
  symm
  rw [← a.project_value,Recovery.Plane.Sheet.Mirror.Time.observe,project_inner,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [UniqueCFT.Entropy.Planar.vacuum_ae face μ,
    (bounded_memLp ρ (a.measurable.mono (observed_le 2 _) le_rfl) a.bounded).coeFn_toLp] with σ h₁ h₂
  rw [unitVector,h₁,h₂,RCLike.inner_apply',map_one,one_mul]

theorem TestedSpan.reflection_integral {b : Bool} {j : Fin 3} {c : ℤ} {n : ℕ}
    (a : TestedSpan β b j c n A) :
    ‖∫ σ, a.value σ * star (a.value (reflection j c σ)) ∂μ‖ ≤ 1 := by
  obtain ⟨C,hC,Q,hQ⟩ := a.reflected
  have he : (∫ σ, a.value σ * star (a.value (reflection j c σ)) ∂μ) =
      ∫ σ, Q.value σ ∂μ := integral_congr_ae (.of_forall fun σ => (hQ σ).symm)
  rw [he,Q.integral]
  have hΩ : ‖(unitVector β)‖ = 1 := UniqueCFT.Entropy.Planar.norm_vacuum face μ
  calc
    _ ≤ ‖(unitVector β)‖ * ‖C ((unitVector β))‖ := norm_inner_le_norm _ _
    _ ≤ 1 := by
      rw [hΩ,one_mul]
      exact (C.le_of_opNorm_le hC _).trans (by rw [one_mul,hΩ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time
end
