module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Definition

/-! # Reduction to the Hilbert norm of an inner magnetic point -/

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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : Gap.Free.Multipole.Jet.Section P.carrier H}
    {x y : P.carrier} {d : ℝ} {i : Fin m} {u : Space}

open Gap.Free.Physical (Realized)

theorem inner_limit (F : Realization P Δ B) (l : Fin m → Fin 2)
    (x y : P.carrier) (ha : Function.Injective a) (hi : a i = 0)
    (ho : ∀ j, j ≠ i → 1 < ‖a j‖) (hφ : Realized F (l i) φ) (hu : ‖u‖ = 1)
    (hv : Tendsto (fun t : ℝ => t * ‖φ.val x (t • u).ofLp‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => t * value F l x y (translated a (t • u))) (𝓝[>] 0) (𝓝 0) := by
  have hp (j) : a j ≠ -p₀ := by
    intro he
    by_cases hj : j = i
    · subst j
      simpa [hi] using (congrArg norm he).trans ((norm_neg _).trans (basis_unit _))
    simpa [he] using ho j hj
  obtain ⟨C,hC,hb⟩ := hφ.bound l i a x y ha hp ho rfl
  have h := hv.const_mul C
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [(approach a u).eventually hb,along_ray ha hu,
    Ioo_mem_nhdsGT (show (0:ℝ)<1 from one_pos)] with t ht hr ht'
  have he : translated a (t • u) i = t • u := by rw [translated,hi,zero_add]
  have hn : ‖translated a (t • u) i‖ = t := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht'.1,hu,mul_one]
  have hl := ht hr (hn.trans_lt ht'.2)
  rw [he] at hl
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ht'.1,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hl ht'.1.le

theorem ray_limit (F : Realization P Δ B) (l : Fin m → Fin 2)
    (hp : F.action.Primary d x) (hq : F.action.Primary d y)
    (ha : Function.Injective a) (hi : a i = 0)
    (hφ : Realized F (l i) φ) (hu : ‖u‖ = 1)
    (hv : Tendsto (fun t : ℝ => t * ‖φ.val x (t • u).ofLp‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => t * value F l x y (translated a (t • u))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨s,hs,ho⟩ := outside ha hi
  have hs' : Function.Injective (s • a) :=
    fun _ _ he => ha (smul_right_injective Space hs.ne' he)
  have hi' : (s • a) i = 0 := by rw [Pi.smul_apply,hi,smul_zero]
  have h := inner_limit F l x y hs' hi' ho hφ hu hv
  have ht := (h.comp (rescale_limit hs)).const_mul ((s^Δ)^m/s)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [along_ray ha hu,(rescale_limit hs).eventually (along_ray hs' hu)] with t ht ht'
  rw [← dilated] at ht'
  simp only [Function.comp_apply,← dilated]
  rw [← scale F l ht hp hq hs ht']
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
