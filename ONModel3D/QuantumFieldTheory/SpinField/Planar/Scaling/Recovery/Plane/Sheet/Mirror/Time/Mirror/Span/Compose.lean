module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Core

/-! A positive double-step gap joins two time words. The projected
right test is carried to the last time layer of each word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step)

local notation "Config" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {A B : Whole ν →L[ℂ] Whole ν} {n m : ℕ}

def Span.comp (a : Span hν n A) (b : Span hν m B) {k : ℕ} (hk : 0 < k) :
    Span hν (n+2*k+m) (A * step hν ^ k * B) where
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
      rw [translate_add,add_neg_cancel,translate_zero]
    have eL : (fun σ => a.value σ * translate p b.value σ * V σ) = fun σ => a.value σ * L σ := by
      funext σ
      change _ = a.value σ * (translate p b.value σ * translate p w σ)
      rw [eW,mul_assoc]
    have eG : translate (-(n:ℤ)) L = translate (2*k:ℕ) G := by
      dsimp only [L]
      rw [translate_add,show -(n:ℤ)+(p:ℤ) = ((2*k:ℕ):ℤ) by omega]
    have eV : translate (-(m:ℤ)) w = translate (-((n+2*k+m:ℕ):ℤ)) V := by
      dsimp only [w]
      rw [translate_add,show -(m:ℤ)+ -(p:ℤ) = -((n+2*k+m:ℕ):ℤ) by omega]
    calc
      _ = observe ν (fun σ => a.value σ * L σ) _ (a.bounded.mul hLb) :=
        observe_congr eL _ _ _ _
      _ = A (observe ν (translate (-(n:ℤ)) L) (translated_measurable _ hML) (translated_bounded _ hLb)) :=
        a.inserts L hL hLb
      _ = A (observe ν (translate (2*k:ℕ) G) (translated_measurable _ hGw) (translated_bounded _ hGb)) :=
        congrArg A (observe_congr eG _ _ _ _)
      _ = A ((step hν ^ k) (observe ν G hGw hGb)) := congrArg A (observe_step hν k hG hGb)
      _ = A ((step hν ^ k) (B (observe ν (translate (-(m:ℤ)) w)
          (translated_measurable _ hMw) (translated_bounded _ hwb)))) :=
        congrArg (fun x => A ((step hν ^ k) x)) (b.inserts w hw hwb)
      _ = _ := congrArg (fun x => A ((step hν ^ k) (B x)))
        (observe_congr eV _ (translated_measurable _ hMV) _ (translated_bounded _ hb))

theorem Span.comp_value (a : Span hν n A) (b : Span hν m B) {k : ℕ} (hk : 0 < k) :
    (a.comp b hk).value = fun σ => a.value σ * translate (n+2*k:ℕ) b.value σ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
