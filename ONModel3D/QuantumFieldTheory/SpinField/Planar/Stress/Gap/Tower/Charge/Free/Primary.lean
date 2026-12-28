module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Smooth

/-! # Magnetic translations and dilations with a primary at the pole -/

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

variable {x y : P.carrier} {d s : ℝ}

theorem value_form (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a) :
    ∃ G : Grading.Form P.carrier, ∀ x y, G x y = value F l x y a := by
  obtain ⟨G,hG⟩ := Gap.Free.Reading.form (P := P.quotient) F.readings.growing
    F.joint F.spin_eq (ρ := fun x : P.carrier => F.point x.val)
    (fun x => F.point_eq x.val) l (injective_motion ha)
  exact ⟨weights p₀ Δ a • G, fun x y => by
    simp only [LinearMap.smul_apply,smul_eq_mul,hG,value,pull]⟩

theorem primary_translation (F : Realization P Δ B) (l : Fin m → Fin 2)
    (x : P.carrier) (ha : Gap.Free.Motion.Admissible p₀ a)
    (hq : F.action.Primary d y) (i : Fin 3) :
    HasDerivAt (fun r : ℝ => value F l x y (translated a (r • basis i)))
      (-value F l (Gap.Free.velocity (physical F.action) i x) y a) 0 := by
  obtain ⟨G,hG⟩ := value_form F l ha
  have hz : passive F.action i y = 0 := by
    rw [passive]
    split <;> simp [hq.kill]
  have he := translation_ward F l x y ha i
  rwa [hz,← hG x 0,map_zero,sub_zero] at he

theorem primary_dilation (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a)
    (hp : F.action.Primary d x) (hq : F.action.Primary d y) :
    HasDerivAt (fun r : ℝ => (r^Δ)^m * value F l x y (r • a)) 0 1 := by
  obtain ⟨G,hG⟩ := value_form F l ha
  refine (dilation_ward F l x y ha).congr_deriv ?_
  simp only [← hG,LinearMap.add_apply,LinearMap.neg_apply,hp.kill,hq.kill,
    add_zero,hp.eigen,hq.eigen,map_smul,map_neg,LinearMap.smul_apply,sub_self]

theorem primary_scale (F : Realization P Δ B) (l : Fin m → Fin 2)
    (hp : F.action.Primary d x) (hq : F.action.Primary d y) (hs : 0 < s)
    (ha : Gap.Free.Motion.Admissible p₀ (s • a)) :
    HasDerivAt (fun r : ℝ => (r^Δ)^m * value F l x y (r • a)) 0 s := by
  have hr := ((hasDerivAt_id' s).div_const s)
  have he := ((primary_dilation F l ha hp hq).comp_of_eq s hr (div_self hs.ne').symm).const_mul
    ((s^Δ)^m)
  simp only [zero_mul,mul_zero] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with r hr'
  simp only [Function.comp_apply,smul_smul,div_mul_cancel₀ _ hs.ne',
    Real.div_rpow (le_of_lt hr') hs.le,div_pow]
  rw [← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero m (Real.rpow_pos_of_pos hs Δ).ne')]

theorem exterior_scale (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Function.Injective a) (hp : F.action.Primary d x) (hq : F.action.Primary d y)
    (t : Space) (s : ℝ) (hs : 0 < s) (hfar : ∀ i, 1 < ‖moved a t s i‖) :
    HasDerivAt (fun r : ℝ => (r^Δ)^m * value F l x y (moved a t r)) 0 s := by
  refine primary_scale F l (a := translated a t) hp hq hs ⟨?_,?_,?_⟩
  · intro i j he
    exact ha (add_right_cancel (smul_right_injective Space hs.ne' he))
  · intro i he
    have h : moved a t s i = 0 := he
    exact (hfar i).not_ge (by rw [h,norm_zero]; exact zero_le_one)
  intro i he
  have h : moved a t s i = -p₀ := he
  simpa [h] using hfar i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
