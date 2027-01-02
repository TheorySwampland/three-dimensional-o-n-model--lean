module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Kelvin
import Mathlib.Tactic.Positivity

/-! For fixed separated spectators, the norm bound for a primary component is uniform in a neighborhood of the origin and in all polarizations of bounded norm. -/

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


include s

theorem local_bound (d : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hn : ∀ i, y i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 (0:Point 2), ∀ v : Primary G₀ Δ d,
      |Flux.read G₀ Δ d l x y v.val| ≤ C * ‖v.val‖ := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hi : Function.Injective (Fin.cons 0 y) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => hn i hi,hy⟩
  obtain ⟨r,hr,he⟩ := has_scale hi
  let f (p : Point 2) := inversion ∘ magnify r (p,y)
  have hz : Good (f 0) := (external l (magnify_injective (p := (0,y)) hr hy) he).good
  have hg : ContinuousAt f 0 := by
    refine continuousAt_pi.mpr fun i => ?_
    have hq : Continuous (fun p => magnify r (p,y) i) := by unfold magnify; fun_prop
    exact (UniqueCFT.Kelvin.inv_smooth (exterior_ne he i)).continuousAt.comp
      (f := fun p => magnify r (p,y) i) hq.continuousAt
  let M (p : Point 2) := r^((n:ℝ)*Δ+d) *
    (Stress.Insertion.Radial.size Δ (f p) * ‖state G₀ Δ l (f p)‖)
  have hs : ContinuousAt M 0 := continuousAt_const.mul
    (((scale_smooth hz Δ Finset.univ).continuousAt.comp hg).mul
      ((state_smooth hc l hz).continuousAt.comp hg).norm)
  have hm : 0 ≤ M 0 := mul_nonneg (Real.rpow_nonneg hr.le _)
    (mul_nonneg (size_pos Δ hz).le (norm_nonneg _))
  refine ⟨M 0 + 1,by positivity,?_⟩
  have hd : ∀ᶠ z in 𝓝 (0:Point 2), ∀ i, 1 < radius (magnify r (z,y) i) := by
    refine eventually_all.mpr fun i => ?_
    have hq : Continuous (fun p => magnify r (p,y) i) := by unfold magnify; fun_prop
    exact (continuous_radius.comp hq).continuousAt.eventually_const_lt (he i)
  filter_upwards [hd,hs.eventually_lt_const (lt_add_one _),hg.eventually hz.eventually]
    with z hq hm' hz'
  intro v
  have hp := Real.rpow_pos_of_pos hr ((n:ℝ)*Δ+d)
  rw [formula hc hb v.property.1 l (p := (z,y)) (Flux.separated hy hq) hr hq,
    abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (size_pos Δ hz')]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm v.val (state G₀ Δ l (f z))) (size_pos Δ hz').le) hp.le) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right hm'.le (norm_nonneg _))
  unfold M f
  exact le_of_eq (by ring)

theorem remote_bound (d : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hn : ∀ i, y i ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u in 𝓝 (0:Point 2), u ≠ 0 → ∀ v : Primary G₀ Δ d,
      radius (inversion u)^(2*d) * |Flux.read G₀ Δ d l (inversion u) y v.val| ≤ C * ‖v.val‖ := by
  have hi : Function.Injective (inversion ∘ y) := inv_injective.comp hy
  have he (i) : (inversion ∘ y) i ≠ 0 := inv_ne (hn i)
  obtain ⟨C,hC,hb⟩ := local_bound s d l hi he
  have hp : 0 < ∏ i, radius (y i)^(2*Δ) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hn i)) _
  refine ⟨C / _,div_pos hC hp,?_⟩
  filter_upwards [hb] with u hu
  intro h₀ v
  by_cases hxy : Function.Injective (Fin.cons (inversion u) y)
  · have hr := reflection_orthogonal (inv_ne h₀)
    have hv := hu (frame s hr v)
    have hk := kelvin s v l hxy (inv_ne h₀) hn
    rw [inv_twice] at hk
    rw [hk,abs_mul,abs_of_pos
      (mul_pos (Real.rpow_pos_of_pos (radius_pos (inv_ne h₀)) _) hp)] at hv
    have hm : ‖(frame s hr v).val‖ = ‖v.val‖ := by
      apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      exact spatial_inner s.geometry.conformal hr _ _
    rw [hm] at hv
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact le_trans (le_of_eq (by ring)) hv
  rw [Flux.read,dite_eq_right hxy]
  simp only [_root_.zero_apply,abs_zero,mul_zero]
  exact mul_nonneg (div_pos hC hp).le (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end
