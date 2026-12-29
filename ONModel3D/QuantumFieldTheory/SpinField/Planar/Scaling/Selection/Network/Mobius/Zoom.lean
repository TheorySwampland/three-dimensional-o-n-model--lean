module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Similarities of tables. They carry the common price of all images to the
new ball, and the norm of a table on a larger sphere is given by the
radial semigroup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Metric Matrix
open Critical.Interaction (Kernel)
open Stress (magneticExtension magneticExtension_spin Tensor)
open Stress.Geometry (radius_smul)
open Stress.Insertion.Radial (Space flow UnitRadius BoundedOrbit)
open scoped InnerProductSpace

/-- A motion after a similarity. -/
def Motion.zoom (h : Motion) (v : Point 2) (t : ℝ) (ht : 0 < t) : Motion where
  base := h.base
  pole := t⁻¹ • (h.pole - v)
  scale := h.scale / t
  pos := div_pos h.pos ht
  frame := h.frame
  orth := h.orth

variable {h : Motion} {v x c : Point 2} {t r κ : ℝ}

theorem Motion.zoom_offset (ht : 0 < t) :
    v + t • x - h.pole = t • (x - (h.zoom v t ht).pole) := by
  change _ = t • (x - t⁻¹ • (h.pole - v))
  rw [smul_sub,smul_inv_smul₀ ht.ne']
  abel

theorem Motion.zoom_map (ht : 0 < t) (x : Point 2) :
    (h.zoom v t ht).map x = h.map (v + t • x) := by
  unfold Motion.map
  rw [Motion.zoom_offset ht,inversion_scale ht.ne',mulVec_smul,smul_smul,← div_eq_mul_inv]
  rfl

theorem Motion.zoom_weight (ht : 0 < t) (x : Point 2) :
    (h.zoom v t ht).weight x = t * h.weight (v + t • x) := by
  unfold Motion.weight
  rw [Motion.zoom_offset ht,radius_smul ht.le]
  change h.scale / t / _ = _
  field_simp

namespace Table

variable {K : Kernel 2} {Δ ρ M : ℝ} {U : Set (Point 2)} {T X Z : Table}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}

/-- The similarity which sends the unit ball to the ball around `v` of
radius `t`. -/
def zoom (Δ : ℝ) (v : Point 2) (t : ℝ) : Table →ₐ[ℝ] Table :=
  push (fun x => v + t • x) fun _ => t^Δ

theorem zoom_zero (Δ t : ℝ) : zoom Δ 0 t = stretch Δ t := by
  rw [zoom,stretch]
  exact congrArg (fun f => push f _) (funext fun x => zero_add _)

theorem act_zoom (ht : 0 < t) (hT : T ∈ Clean U) (hp : ∀ x ∈ U, v + t • x ≠ h.pole) :
    act Δ h (zoom Δ v t T) = act Δ (h.zoom v t ht) T := by
  rw [zoom,act,act,push_push]
  refine push_congr hT (fun x _ => (Motion.zoom_map ht x).symm) fun x hx => ?_
  rw [Motion.zoom_weight,Real.mul_rpow ht.le (Motion.weight_pos (hp x hx)).le]

theorem Moved.zoom (ht : 0 < t) (hT : T ∈ Clean (Ball c r)) (h : Moved hν F p Q Δ T c r M) :
    Moved hν F p Q Δ (zoom Δ v t T) (v + t • c) (t*r) M := by
  intro k h₀ hf
  have hr : 0 < r := pos_of_mul_pos_right hf.size ht.le
  have hs : radius ((k.zoom v t ht).pole - c) * t = radius (k.pole - (v + t • c)) := by
    rw [radius_comm k.pole,Motion.zoom_offset ht,radius_smul ht.le,radius_comm c,mul_comm]
  have hf' : Far (k.zoom v t ht) c r 1024 := by
    refine ⟨hr,hf.factor,le_of_mul_le_mul_right ?_ ht⟩
    rw [hs]
    exact (le_of_eq (by ring)).trans hf.far
  have hp : ∀ x ∈ Ball c r, v + t • x ≠ k.pole := by
    intro x hx he
    refine (hf'.relax hr le_rfl (by linarith only [hr])).apart hx ?_
    change x = t⁻¹ • (k.pole - v)
    rw [← he,add_sub_cancel_left,inv_smul_smul₀ ht.ne']
  have hP := h (k.zoom v t ht) (by rw [Motion.zoom_map,h₀]) hf'
  rw [act_zoom ht hT hp]
  rw [Motion.zoom_weight] at hP
  rwa [show 2*(k.weight (v + t • c) * (t*r)) = 2*(t * k.weight (v + t • c) * r) by ring]

/-- Values do not change under dilations. -/
theorem value_stretch (hK : (magneticExtension K).IsConformal fun _ => Δ) (ht : 0 < t)
    (hT : T ∈ Clean U) : value K (stretch Δ t T) = value K T := by
  have hi : Function.Injective fun x : Point 2 => t • x := smul_right_injective _ ht.ne'
  refine value_push (symmetric hK) hi.injOn (fun {n} l x hx _ => ?_) hT
  have h := (hK.primary n (.inl ∘ l) x hx).1 1 0 t (by simp) ht
  have hl : ScalarStressKernel.transform 1 ∘ (.inl ∘ l) =
      (.inl ∘ l : Fin n → Fin 2 ⊕ Tensor) := rfl
  rw [hl] at h
  simp only [magneticExtension_spin,ScalarStressKernel.dimension,Function.comp_apply,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_mulVec,add_zero] at h
  change _ * K n l (fun i => t • x i) = _
  rw [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← mul_assoc,Real.rpow_neg ht.le,
    mul_comm (n:ℝ),Real.rpow_mul_natCast ht.le,mul_inv_cancel₀
      (pow_pos (Real.rpow_pos_of_pos ht _) _).ne',one_mul]

/-- The norm on a larger sphere is the norm after the radial semigroup. -/
theorem sphere_state (hK : (magneticExtension K).IsConformal fun _ => Δ)
    (hb : BoundedOrbit (magneticExtension K) Δ) (hρ : 0 < ρ) (h₁ : 1 ≤ ρ)
    (hZ : Z ∈ Clean (Inner 0 1)) :
    value K (Z * act Δ (sphere 0 ρ hρ) Z) =
      ‖flow (magneticExtension K) Δ ρ⁻¹ (state K Δ Z)‖^2 := by
  have ht : UnitRadius ρ⁻¹ := ⟨inv_pos.mpr hρ,inv_le_one_of_one_le₀ h₁⟩
  have hZ' : Z ∈ Clean (Inner 0 ρ) := clean_mono (inner_mono h₁) hZ
  have hc : (sphere 0 ρ hρ).pole ∉ Inner 0 ρ := fun h => h.1 rfl
  have hm := clean_mul hZ' (clean_act (Δ := Δ) (sphere 0 ρ hρ) hZ' hc) (side_apart hρ side_inner)
  have hsZ : stretch Δ ρ⁻¹ Z ∈ Clean (Inner 0 1) := by
    refine clean_mono ?_ (clean_push _ (smul_right_injective _ ht.1.ne').injOn hZ)
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨smul_ne_zero ht.1.ne' hx.1,?_⟩
    have h := hx.2
    rw [sub_zero] at h
    change radius (ρ⁻¹ • x - 0) < 1
    rw [sub_zero,radius_smul ht.1.le]
    exact (mul_le_of_le_one_left (radius_nonneg _) ht.2).trans_lt h
  have he : stretch Δ ρ⁻¹ (act Δ (sphere 0 ρ hρ) Z) =
      act Δ (sphere 0 1 one_pos) (stretch Δ ρ⁻¹ Z) := by
    have h₁ : stretch Δ ρ⁻¹ (act Δ (sphere 0 ρ hρ) Z) =
        push ((fun x => ρ⁻¹ • x) ∘ (sphere 0 ρ hρ).map)
          (fun x => (sphere 0 ρ hρ).weight x^Δ * ρ⁻¹^Δ) Z := push_push _ _ _ _ Z
    have h₂ : act Δ (sphere 0 1 one_pos) (stretch Δ ρ⁻¹ Z) =
        push ((sphere 0 1 one_pos).map ∘ fun x => ρ⁻¹ • x)
          (fun x => ρ⁻¹^Δ * (sphere 0 1 one_pos).weight (ρ⁻¹ • x)^Δ) Z := push_push _ _ _ _ Z
    rw [h₁,h₂]
    refine push_congr hZ (fun x hx => ?_) fun x hx => ?_
    · change ρ⁻¹ • ((0 : Point 2) + ρ^2 • (1 : Tensor) *ᵥ inversion (x - 0)) =
        (0 : Point 2) + (1:ℝ)^2 • (1 : Tensor) *ᵥ inversion (ρ⁻¹ • x - 0)
      rw [zero_add,zero_add,one_mulVec,one_mulVec,sub_zero,sub_zero,
        inversion_scale ht.1.ne',inv_inv,smul_smul,one_pow,one_smul]
      congr 1
      field_simp
    · change (ρ^2 / radius (x - 0)^2)^Δ * ρ⁻¹^Δ = ρ⁻¹^Δ * ((1:ℝ)^2 / radius (ρ⁻¹ • x - 0)^2)^Δ
      rw [sub_zero,sub_zero,radius_smul ht.1.le,mul_comm]
      congr 2
      have := (Stress.Geometry.radius_pos hx.1).ne'
      field_simp
  rw [← value_stretch hK ht.1 hm,map_mul,he,mul_comm,← inner_state hK hsZ hsZ,
    state_stretch hK hb ht hZ,real_inner_self_eq_norm_sq]

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
