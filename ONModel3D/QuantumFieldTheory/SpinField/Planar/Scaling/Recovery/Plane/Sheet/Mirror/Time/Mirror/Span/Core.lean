module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror

/-! A time word acts between its first and last time layers. The last
representative may use the immediately following layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper)
open Scaling.Equator.Loop.Time.Light.Plane (Whole step)
open scoped ComplexInnerProductSpace

local notation "Config" => SpinConfiguration 2
local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum face (ProbabilityMeasure.toMeasure v)

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
  {A : Whole ν →L[ℂ] Whole ν}

def observe (ν : ProbabilityMeasure Config) (F : Config → ℂ) (hm : Measurable F) (hF : Bounded F) : Whole ν :=
  project ((bounded_memLp ν hm hF).toLp F)

theorem observe_congr {F G : Config → ℂ} (h : F = G) (hmF : Measurable F) (hmG : Measurable G)
    (hF : Bounded F) (hG : Bounded G) : observe ν F hmF hF = observe ν G hmG hG := by
  subst G
  rfl

theorem observe_read (F : Config → ℂ) {S : Set Site} (hm : Measurable[observed 2 S] F) (hF : Bounded F) :
    observe ν F (hm.mono (observed_le 2 S) le_rfl) hF = project (readLp ν F hm hF) := rfl

theorem translated_measurable (t : ℤ) {F : Config → ℂ} (h : Measurable F) : Measurable (translate t F) :=
  h.comp (continuous_shift _).measurable

theorem translated_bounded (t : ℤ) {F : Config → ℂ} (h : Bounded F) : Bounded (translate t F) :=
  h.comp _

theorem observe_step (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) {F : Config → ℂ}
    (hm : Measurable[observed 2 (upper 0 0)] F) (hF : Bounded F) :
    observe ν (translate (2*k:ℕ) F) (translated_measurable _ (hm.mono (observed_le 2 _) le_rfl))
      (hF.comp _) = (step hν ^ k) (observe ν F (hm.mono (observed_le 2 _) le_rfl) hF) := by
  have hT := translate_upper hm (2*k:ℕ)
  have h := future_read hν (2*k) F hm hF hT
  rwa [forward_step_pow] at h

def SpanInserts (_ : IsFreeBoundaryState betaChi ν) (n : ℕ)
    (Z : Config → ℂ) (hm : Measurable Z) (hZ : Bounded Z) (A : Whole ν →L[ℂ] Whole ν) : Prop :=
  ∀ V : Config → ℂ, ∀ (hV : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] V) (hb : Bounded V),
    observe ν (fun σ => Z σ * V σ) (hm.mul (hV.mono (observed_le 2 _) le_rfl)) (hZ.mul hb) =
      A (observe ν (translate (-(n:ℤ)) V) (translated_measurable _ (hV.mono (observed_le 2 _) le_rfl))
        (translated_bounded _ hb))

structure Span (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (A : Whole ν →L[ℂ] Whole ν) where
  value : Config → ℂ
  measurable : Measurable[observed 2 (upper 0 0 ∩ lower 0 ((n:ℤ)+1))] value
  bounded : Bounded value
  inserts : SpanInserts hν n value (measurable.mono (observed_le 2 _) le_rfl) bounded A

theorem Span.future {n : ℕ} (a : Span hν n A) : Measurable[observed 2 (upper 0 0)] a.value :=
  a.measurable.mono (observed_mono Set.inter_subset_left) le_rfl

def Block.toSpan (a : Block hν A) : Span hν 0 A where
  value := a.value
  measurable := a.measurable
  bounded := a.bounded
  inserts := by
    intro V hV hb
    have he : translate (-((0:ℕ):ℤ)) V = V := by simp only [Nat.cast_zero,neg_zero,translate_zero]
    have hv := observe_congr (ν := ν) he (translated_measurable _ (hV.mono (observed_le 2 _) le_rfl))
      (hV.mono (observed_le 2 _) le_rfl) (translated_bounded _ hb) hb
    exact (a.apply_project V hV hb).trans (congrArg A hv).symm

theorem Span.project_value {n : ℕ} (a : Span hν n A) :
    observe ν a.value (a.measurable.mono (observed_le 2 _) le_rfl) a.bounded = A (Ω(ν)) := by
  let O : Config → ℂ := fun _ => 1
  have ho : Bounded O := ⟨1,by simp [O]⟩
  have hm : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] O := measurable_const
  have h := a.inserts O hm ho
  have hL : (fun σ => a.value σ * O σ) = a.value := funext fun σ => mul_one _
  have hR : translate (-(n:ℤ)) O = O := rfl
  have hm' := hm.mono (observed_le 2 _) le_rfl
  have ha := a.measurable.mono (observed_le 2 _) le_rfl
  exact (observe_congr (ν := ν) hL (ha.mul hm') ha (a.bounded.mul ho) a.bounded).symm.trans
    (h.trans (congrArg A ((observe_congr (ν := ν) hR (translated_measurable _ hm') hm'
      (translated_bounded _ ho) ho).trans (project_one ν hm ho))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Time
end
