module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Primary

/-! # The Laplacian of primary magnetic readings in the chart -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

open Gap.Free.Motion (exceptions)
open Gap.Free (velocity Second TraceAt)

variable {x y : P.carrier} {d : ℝ} {t : Space}

theorem translated_add (a : Fin m → Space) (t u : Space) :
    translated a (t+u) = translated (translated a t) u := by
  ext j
  simp only [translated,add_assoc]

theorem translation_line (F : Realization P Δ B) (l : Fin m → Fin 2)
    (x : P.carrier) (ha : Function.Injective a) (hq : F.action.Primary d y)
    (i : Fin 3) {r : ℝ} (hr : t + r • basis i ∉ exceptions p₀ a) :
    HasDerivAt (fun s : ℝ => value F l x y (translated a (t + s • basis i)))
      (-value F l (velocity (physical F.action) i x) y (translated a (t + r • basis i))) r := by
  have he := (primary_translation F l x (regular ha hr) hq i).comp_of_eq r
    ((hasDerivAt_id' r).sub_const r) (by simp)
  convert he using 1
  · funext s
    rw [Function.comp_apply,← translated_add,add_assoc,← add_smul,add_sub_cancel]
  · rw [mul_one]

theorem translation_second (F : Realization P Δ B) (l : Fin m → Fin 2)
    (x : P.carrier) (ha : Function.Injective a) (ht : t ∉ exceptions p₀ a)
    (hq : F.action.Primary d y) (i : Fin 3) :
    Second (fun s : ℝ => value F l x y (translated a (t + s • basis i)))
      (value F l (velocity (physical F.action) i (velocity (physical F.action) i x)) y
        (translated a t)) := by
  let w := velocity (physical F.action) i x
  refine ⟨fun s => -value F l w y (translated a (t + s • basis i)),?_,?_⟩
  · have h : Tendsto (fun r : ℝ => t + r • basis i) (𝓝 0) (𝓝 t) := by
      simpa using (show Continuous (fun r : ℝ => t + r • basis i) by fun_prop).tendsto 0
    have hu := h ((exceptions p₀ a).finite_toSet.isClosed.isOpen_compl.mem_nhds ht)
    filter_upwards [hu] with r hr
    exact translation_line F l x ha hq i hr
  simpa only [zero_smul,add_zero,neg_neg] using!
    (translation_line F l w ha (t := t) hq i (r := 0) (by simpa using ht)).neg

theorem trace_at (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Function.Injective a) (ht : t ∉ exceptions p₀ a)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hq : F.action.Primary d y) :
    TraceAt (fun u => value F l x y (translated a u)) t 0 := by
  refine ⟨_,translation_second F l x ha ht hq,?_⟩
  obtain ⟨G,hG⟩ := value_form F l (regular ha ht)
  have hv := Gap.Free.velocity_laplace (physical_law F.filtration.law)
    (Gap.Free.reverse_nil (F.filtration.levels.nil P.quotient.covers 2))
    (physical_primary hp) ((physical_laplace x).trans hl)
  simp only [← hG]
  rw [← LinearMap.sum_apply,← map_sum,hv,map_zero,LinearMap.zero_apply]

theorem trace (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hq : F.action.Primary d y) :
    TraceAt (fun u => value F l x y (translated a u)) 0 0 :=
  trace_at F l ha.injective ha.zero_regular hp hl hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
