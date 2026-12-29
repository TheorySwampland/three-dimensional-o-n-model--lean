module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Translate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Exchange the time and horizontal axes, with the first reflecting plane moved to zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal

open MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (lower upper mirror reindex measurable_reindex reindex_symm)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation axisReflection)
open scoped ComplexConjugate

local notation "Config" => SpinConfiguration 2

private def exchange : Equiv.Perm Site :=
  Function.Involutive.toPerm (fun x i => x (Equiv.swap (0 : Fin 3) 1 i)) fun x =>
    funext fun i => congrArg x (Equiv.swap_apply_self 0 1 i)

private def chart (m : ℤ) : Equiv.Perm Site :=
  exchange.trans (Equiv.addLeft (Pi.single (0 : Fin 3) (-m)))

private theorem chart_apply (m : ℤ) (x : Site) (i : Fin 3) :
    chart m x i = (Pi.single (0 : Fin 3) (-m) : Site) i + x (Equiv.swap (0 : Fin 3) 1 i) := rfl

private theorem chart_embedding (m : ℤ) : MeasurableEmbedding (reindex (N := 2) (chart m)) :=
  (reindex (N := 2) (chart m)).continuous.measurableEmbedding
    (Function.LeftInverse.injective (reindex_symm (chart m)))

variable {ν : ProbabilityMeasure Config}

private theorem chart_preserving (hν : IsFreeBoundaryState betaChi ν) (m : ℤ) :
    MeasurePreserving (reindex (N := 2) (chart m)) ν.toMeasure ν.toMeasure := by
  have hc := (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap (0 : Fin 3) 1) (fun _ => 1) (fun _ => Or.inl rfl)
  have h := hc.comp (Scaling.Thermal.Bond.shift_preserves hν (Pi.single 0 (-m)))
  convert h using 1
  funext σ x
  change σ (chart m x) = σ (Pi.single 0 (-m) + signedPermutation (Equiv.swap 0 1) (fun _ => 1) x)
  apply congrArg σ
  funext i
  simp only [chart_apply, Pi.add_apply, signedPermutation, one_mul]

private theorem chart_side (m c : ℤ) (b : Bool) {F : Config → ℂ}
    (hF : Measurable[observed 2 (half b 1 c)] F) :
    Measurable[observed 2 (half b 0 (c-m))] (F ∘ reindex (chart m)) := by
  refine hF.comp (measurable_reindex (e := chart m) fun x => ?_)
  cases b
  · change chart m x 0 ≤ c-m ↔ x 1 ≤ c
    simp only [chart_apply, Pi.single_eq_same, Equiv.swap_apply_left]
    omega
  · change c-m ≤ chart m x 0 ↔ c ≤ x 1
    simp only [chart_apply, Pi.single_eq_same, Equiv.swap_apply_left]
    omega

private theorem chart_reflection (m c : ℤ) (σ : Config) :
    reindex (chart m) (reflection 0 (c-m) σ) = reflection 1 c (reindex (chart m) σ) := by
  funext x
  change σ (mirror 0 (c-m) (chart m x)) = σ (chart m (mirror 1 c x))
  apply congrArg σ
  funext i
  change axisReflection 0 (2*(c-m)) (chart m x) i =
    chart m (axisReflection 1 (2*c) x) i
  fin_cases i <;> simp [chart_apply, axisReflection, Equiv.swap_apply_def]
  ring

private theorem chart_shift (m s : ℤ) (σ : Config) :
    reindex (chart m) (shift (Pi.single (1 : Fin 3) s) σ) =
      shift (Pi.single (0 : Fin 3) s) (reindex (chart m) σ) := by
  funext x
  change σ (Pi.single (1 : Fin 3) s + chart m x) =
    σ (chart m (Pi.single (0 : Fin 3) s + x))
  apply congrArg σ
  funext i
  fin_cases i <;> simp [chart_apply, Equiv.swap_apply_def]

private theorem reflected_integral (hν : IsFreeBoundaryState betaChi ν) (m c : ℤ) (F : Config → ℂ) :
    (∫ σ, (F ∘ reindex (chart m)) σ * conj ((F ∘ reindex (chart m)) (reflection 0 (c-m) σ))
      ∂ν.toMeasure) = ∫ σ, F σ * conj (F (reflection 1 c σ)) ∂ν.toMeasure := by
  simpa only [Function.comp_apply, chart_reflection] using
    (chart_preserving hν m).integral_comp (chart_embedding m)
      (fun σ => F σ * conj (F (reflection 1 c σ)))

/-- A horizontal Gram pairing becomes the time-axis pairing with the
same reflected estimates and with the translation now in direction one. -/
theorem swap (hν : IsFreeBoundaryState betaChi ν) (m n : ℤ) {F G : Config → ℂ}
    (hF : Measurable[observed 2 (half false 1 m)] F)
    (hG : Measurable[observed 2 (half true 1 n)] G)
    (hFb : Time.Bounded F) (hGb : Time.Bounded G)
    (hFr : ‖∫ σ, F σ * conj (F (reflection 1 m σ)) ∂ν.toMeasure‖ ≤ 1)
    (hGr : ‖∫ σ, G σ * conj (G (reflection 1 n σ)) ∂ν.toMeasure‖ ≤ 1) :
    ∃ F' G' : Config → ℂ, Time.Bounded F' ∧ Time.Bounded G' ∧
      Measurable[observed 2 (half false 0 0)] F' ∧
      Measurable[observed 2 (half true 0 (n-m))] G' ∧
      ‖∫ σ, F' σ * conj (F' (reflection 0 0 σ)) ∂ν.toMeasure‖ ≤ 1 ∧
      ‖∫ σ, G' σ * conj (G' (reflection 0 (n-m) σ)) ∂ν.toMeasure‖ ≤ 1 ∧
      ∀ j : ℤ, (∫ σ, F σ * Time.translate (-2*j) G σ ∂ν.toMeasure) =
        ∫ σ, F' σ * G' (shift (Pi.single (1 : Fin 3) (-2*j)) σ) ∂ν.toMeasure := by
  refine ⟨F ∘ reindex (chart m), G ∘ reindex (chart m), hFb.comp _, hGb.comp _,
    ?_, chart_side m n true hG, ?_, ?_, fun j => ?_⟩
  · exact (sub_self m) ▸ chart_side m m false hF
  · simpa only [sub_self] using (show ‖∫ σ, (F ∘ reindex (chart m)) σ *
        conj ((F ∘ reindex (chart m)) (reflection 0 (m-m) σ)) ∂ν.toMeasure‖ ≤ 1 by
      rwa [reflected_integral hν m m F])
  · rwa [reflected_integral hν m n G]
  have h := (chart_preserving hν m).integral_comp (chart_embedding m)
    (fun σ => F σ * G (shift (Pi.single (0 : Fin 3) (-2*j)) σ))
  simpa only [Function.comp_apply, Time.translate, chart_shift] using h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Horizontal
end
