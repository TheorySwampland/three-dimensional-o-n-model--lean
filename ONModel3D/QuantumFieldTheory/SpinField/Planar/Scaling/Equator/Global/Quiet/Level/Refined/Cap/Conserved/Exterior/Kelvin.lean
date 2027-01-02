module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Kelvin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Kelvin transformation of an arbitrary primary component, with its own energy and the actual reflected radial vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale reflected_scale reflected_word reflected_size)
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Visible.Spin (Family)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open Flux (read formula Slice kernel move)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d r t : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    (s : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary G₀ Δ d


theorem factor (n : ℕ) (Δ d : ℝ) (hx : x ≠ 0) (hr : 0 < r) :
    (r * radius x ^ 2) ^ ((n:ℝ)*Δ+d) =
      r ^ ((n:ℝ)*Δ+d) * radius x ^ (2*d) * (radius x ^ (2*Δ)) ^ n := by
  have hv := radius_pos hx
  have he : radius x ^ 2 = radius x ^ (2:ℝ) := (Real.rpow_two _).symm
  rw [Real.mul_rpow hr.le (by positivity),he,← Real.rpow_mul hv.le,
    ← Real.rpow_mul_natCast hv.le,mul_assoc,← Real.rpow_add hv]
  congr 2
  ring

theorem kelvin (v : P₀) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (hx : x ≠ 0) (hy : ∀ i, y i ≠ 0) :
    Flux.read G₀ Δ d l (inversion x) (inversion ∘ y) (frame s (reflection_orthogonal hx) v).val =
      (radius x ^ (2*d) * ∏ i, radius (y i) ^ (2*Δ)) * Flux.read G₀ Δ d l x y v.val := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hy' := (Fin.cons_injective_iff.mp hxy).2
  have hd (i) : y i ≠ x := fun e => (Fin.cons_injective_iff.mp hxy).1 ⟨i,e⟩
  obtain ⟨r,hr,hu,hm,hk⟩ := reflected_scale hx hd
  let t := r * radius x ^ 2
  let w := frame s (reflection_orthogonal hx) v
  let z := inversion ∘ magnify r (x,y)
  have ht : 0 < t := mul_pos hr (sq_pos_of_pos (radius_pos hx))
  have hi : Function.Injective (Fin.cons (inversion x) (inversion ∘ y)) := by
    rw [← Fin.comp_cons]
    exact inv_injective.comp hxy
  have h₁ (i) : 1 < radius (magnify r (x,y) i) := lt_trans (by norm_num) (hm i)
  have h₂ (i) : 1 < radius (magnify t (inversion x,inversion ∘ y) i) :=
    lt_trans (by norm_num) (hk i)
  have hz : Good z := (external l (magnify_injective (p := (x,y)) hr hy') h₁).good
  have he : inversion ∘ magnify t (inversion x,inversion ∘ y) =
      (fun i => ((Stress.reflection x).mulVec ∘ z) i + -(r⁻¹ • inversion x)) :=
    funext fun i => reflected_word hx (hy i) (hd i) hr
  have hq : Good (inversion ∘ magnify t (inversion x,inversion ∘ y)) :=
    (external l (magnify_injective (p := (inversion x,inversion ∘ y)) ht
      (inv_injective.comp hy')) h₂).good
  have hw (i) : radius (((Stress.reflection x).mulVec ∘ z) i) < 1/3 := by
    rw [Function.comp_apply,radius_reflected hx]
    change radius (inversion (magnify r (x,y) i)) < 1/3
    rw [inv_radius (exterior_ne h₁ i),← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (hm i)
  have he' := Stress.Multiple.Expansion.Window.lowest_translate hc w.property.2
    l (hz.spatial (reflection_orthogonal hx)) hw hu (he ▸ hq)
  have hg : ⟪w.val,state G₀ Δ l (inversion ∘ magnify t (inversion x,inversion ∘ y))⟫ =
      ⟪v.val,state G₀ Δ l z⟫ := by
    rw [he,← he',← spatial_state hc (reflection_orthogonal hx) l hz]
    exact spatial_inner hc (reflection_orthogonal hx) _ _
  have hr₁ := formula hc hb w.property.1 l (p := (inversion x,inversion ∘ y)) hi ht h₂
  have hr₂ := formula hc hb v.property.1 l (p := (x,y)) hxy hr h₁
  dsimp only at hr₁ hr₂
  rw [hg] at hr₁
  unfold t at hr₁
  rw [reflected_size hx hy hd hr,factor n Δ d hx hr] at hr₁
  refine hr₁.trans ?_
  rw [hr₂]
  have ha := pow_ne_zero n (Real.rpow_pos_of_pos (radius_pos hx) (2*Δ)).ne'
  unfold z
  generalize (radius x ^ (2*Δ)) ^ n = c at ha ⊢
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end
