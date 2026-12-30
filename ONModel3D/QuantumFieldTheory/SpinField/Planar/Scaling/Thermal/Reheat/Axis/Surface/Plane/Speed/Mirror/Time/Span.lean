module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Mirror.Span.Reflected

/-! A span records the action of a finite interval of spin layers,
with enough information to evaluate every later observable. -/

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

structure Tested (β : Band) (b : Bool) (j : Fin 3) (m : ℤ) (A : Whole β →L[ℂ] Whole β)
    extends Block β A where
  side : Measurable[observed 2 (half b j m)] value
  reflected : ∃ C : Whole β →L[ℂ] Whole β, ‖C‖ ≤ 1 ∧ ∃ Q : Block β C,
    ∀ σ, Q.value σ = value σ * conj (value (reflection j m σ))

variable {A : Whole β →L[ℂ] Whole β}

theorem observe_step (β : Band) (k : ℕ) {F : Config → ℂ}
    (hm : Measurable[observed 2 (upper 0 0)] F) (hF : Bounded F) :
    Read (XY.freeState β) (translate (2*k:ℕ) F) (translated_measurable _ (hm.mono (observed_le 2 _) le_rfl))
      (hF.comp _) = (step β ^ k) (Read (XY.freeState β) F (hm.mono (observed_le 2 _) le_rfl) hF) := by
  have hT := translate_upper hm (2*k:ℕ)
  have h := future_read β (2*k) F hm hF hT
  rwa [forward_step_pow] at h

def SpanInserts (β : Band) (n : ℕ)
    (Z : Config → ℂ) (hm : Measurable Z) (hZ : Bounded Z) (A : Whole β →L[ℂ] Whole β) : Prop :=
  ∀ V : Config → ℂ, ∀ (hV : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] V) (hb : Bounded V),
    Read (XY.freeState β) (fun σ => Z σ * V σ) (hm.mul (hV.mono (observed_le 2 _) le_rfl)) (hZ.mul hb) =
      A (Read (XY.freeState β) (translate (-(n:ℤ)) V) (translated_measurable _ (hV.mono (observed_le 2 _) le_rfl))
        (translated_bounded _ hb))

structure Span (β : Band) (n : ℕ) (A : Whole β →L[ℂ] Whole β) where
  value : Config → ℂ
  measurable : Measurable[observed 2 (upper 0 0 ∩ lower 0 ((n:ℤ)+1))] value
  bounded : Bounded value
  inserts : SpanInserts β n value (measurable.mono (observed_le 2 _) le_rfl) bounded A

theorem Span.future {n : ℕ} (a : Span β n A) : Measurable[observed 2 (upper 0 0)] a.value :=
  a.measurable.mono (observed_mono Set.inter_subset_left) le_rfl

def Block.toSpan (a : Block β A) : Span β 0 A where
  value := a.value
  measurable := a.measurable
  bounded := a.bounded
  inserts := by
    intro V hV hb
    have he : translate (-((0:ℕ):ℤ)) V = V := by simp only [Nat.cast_zero,neg_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero]
    have hv := observe_congr (ν := ρ) he (translated_measurable _ (hV.mono (observed_le 2 _) le_rfl))
      (hV.mono (observed_le 2 _) le_rfl) (translated_bounded _ hb) hb
    exact (a.apply_project V hV hb).trans (congrArg A hv).symm

theorem Span.project_value {n : ℕ} (a : Span β n A) :
    Read (XY.freeState β) a.value (a.measurable.mono (observed_le 2 _) le_rfl) a.bounded = A ((unitVector β)) := by
  let O : Config → ℂ := fun _ => 1
  have ho : Bounded O := ⟨1,by simp [O]⟩
  have hm : Measurable[observed 2 (upper 0 ((n:ℤ)+1))] O := measurable_const
  have h := a.inserts O hm ho
  have hL : (fun σ => a.value σ * O σ) = a.value := funext fun σ => mul_one _
  have hR : translate (-(n:ℤ)) O = O := rfl
  have hm' := hm.mono (observed_le 2 _) le_rfl
  have ha := a.measurable.mono (observed_le 2 _) le_rfl
  exact (observe_congr (ν := ρ) hL (ha.mul hm') ha (a.bounded.mul ho) a.bounded).symm.trans
    (h.trans (congrArg A ((observe_congr (ν := ρ) hR (translated_measurable _ hm') hm'
      (translated_bounded _ ho) ho).trans (project_one ρ hm ho))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Time
end
