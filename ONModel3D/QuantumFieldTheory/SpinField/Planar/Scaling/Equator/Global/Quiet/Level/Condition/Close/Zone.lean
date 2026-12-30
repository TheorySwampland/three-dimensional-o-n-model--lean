module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Ordinary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The upper density is sampled at reflected sites. Its agreement
in a tube around the physical region gives the exact lattice agreement
required by the collar comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Filter StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (samplePoint)
open Equator.Plane (layer place)
open QFTInfra.Foundation (Point)
open Strong (trimmed trimmed_upper zone mem_zone)
open Mesh (location norm_location sample dose_pos)
open Quantum (state)
open UniqueCFT.Entropy (Sweep.embed)
open scoped Topology

def base (z : ℂ) : Point 2 := ![0, z.re, z.im]

theorem base_le (z : ℂ) : ‖base z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  fin_cases j
  · simp [base]
  · exact Complex.abs_re_le_norm z
  exact Complex.abs_im_le_norm z

def Along (D : Set ℂ) (b L : ℝ) (F G : Point 2 → ℝ) : Prop :=
  ∀ z ∈ D, ∀ x : Point 2, 0 ≤ x 0 → ‖x - base z‖ ≤ 4*b → F x = G x ∧ L ≤ F x

variable {t : ℕ → ℝ} {i m n : ℕ} {a : Spacing}
    {z : Collision.UnitFn} {Δ C R b α T ε : ℝ} {D : Set ℂ} {F G : Point 2 → ℝ}

theorem base_sample (he : a.val = Real.exp (-t i)) (p : UniqueCFT.Entropy.Sweep.Site) :
    base (samplePoint t i p) = location a (place p) := by
  funext j
  fin_cases j <;> simp [base,place,location,samplePoint,← he]

theorem distance (p : UniqueCFT.Entropy.Sweep.Site) (x : Site) :
    ‖location a x - location a (place p)‖ = a.val * dist x (place p) := by
  have h : location a x - location a (place p) = location a (x - place p) := by
    funext j
    by_cases hj : j = 0
    · subst j
      simp [location,place]
    simp [location,hj,mul_sub]
  rw [h,norm_location,dist_eq_norm]

theorem sample_bound (hF : Upper (3-Δ) (C*T) F) :
    sample z a (trimmed m F) n ≤ (C*T) • sample z a (cover Δ m) n := by
  intro x
  rw [Pi.smul_apply,smul_eq_mul,Mesh.sample_apply,Mesh.sample_apply,cover_apply,trimmed,trimmed,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hF.le _) (Strong.trim_nonneg _ _)) (dose_pos _ _).le

theorem tube_bound (z : Collision.UnitFn) (he : a.val = Real.exp (-t i))
    (hΔ : Δ < 3) (hCT : 0 ≤ C*T) (hF : Upper (3-Δ) (C*T) F)
    (ha : Along D b (α*T) (trimmed m F) (trimmed m G))
    (x : ↥(box n)) (hx : tube a (4*b) (zone t D i n) x.val) :
      sample z a (trimmed m F) n x = sample z a (trimmed m G) n x ∧
      α*T*Mesh.dose z a ≤ sample z a (trimmed m F) n x ∧
        sample z a (trimmed m F) n x ≤ C*T*Mesh.dose z a := by
    obtain ⟨p,hp,hp'⟩ := hx
    have hx' : 0 ≤ location a x.val 0 := by
      simp only [Mesh.location_apply,ite_true,Int.cast_abs]
      exact mul_nonneg a.property.le (abs_nonneg _)
    obtain ⟨he',hl⟩ := ha _ (mem_zone.mp hp).2 _ hx' (by rwa [base_sample he,distance])
    have hu := ((trimmed_upper hF m).le (location a x.val)).trans (mul_le_of_le_one_right hCT
      (Sphere.weight_le (sub_nonneg.mpr hΔ.le) _))
    exact ⟨congrArg (· * Mesh.dose z a) he',mul_le_mul_of_nonneg_right hl (dose_pos z a).le,
      mul_le_mul_of_nonneg_right hu (dose_pos z a).le⟩

theorem compare_zone (h : Comparison z a Δ T R b α C ε m n) (he : a.val = Real.exp (-t i))
    (hΔ : Δ < 3) (hCT : 0 ≤ C*T) (hd : ∀ x ∈ D, ‖x‖ ≤ R)
    (hF : Upper (3-Δ) (C*T) F) (hG : Upper (3-Δ) (C*T) G)
    (ha : Along D b (α*T) (trimmed m F) (trimmed m G)) :
    ∀ᶠ k in atTop, Read.Align.Close (Strong.sampled (zone t D) (i,n,k))
      ((state (fun _ => sample z a (trimmed m F))).val (i,n,k))
      ((state (fun _ => sample z a (trimmed m G))).val (i,n,k)) (ε/2) := by
  have hz : zone t D i n ⊆ layer n := fun _ hp => (mem_zone.mp hp).1
  have hr (p) (hp : p ∈ zone t D i n) : a.val * ‖place p‖ ≤ R := by
    rw [← norm_location,← base_sample he]
    exact (base_le _).trans (hd _ (mem_zone.mp hp).2)
  have hm := trimmed_upper hF m
  have ht := h hz hr (Actual.sampled z a (trimmed m F) n) (Actual.sampled z a (trimmed m G) n)
    (Mesh.sample_nonneg z a hm.nonneg n)
    (Mesh.sample_nonneg z a (trimmed_upper hG m).nonneg n)
    (sample_bound (z := z) (a := a) (m := m) (n := n) hF)
    (sample_bound (z := z) (a := a) (m := m) (n := n) hG)
    (tube_bound z he hΔ hCT hF ha)
  filter_upwards [ht] with k hk
  rw [Strong.sampled_eq (P := zone t D) (i,n,k) hz,Quantum.state_apply,Quantum.state_apply]
  exact hk

theorem Along.trim (ha : Along D b (α*T) F G) (hd : ∀ x ∈ D, ‖x‖ ≤ R) :
    ∀ᶠ m in atTop, Along D b (α*T) (trimmed m F) (trimmed m G) := by
  filter_upwards [Strong.trimmed_eq_on F (R+4*b),Strong.trimmed_eq_on G (R+4*b)]
    with m hf hg z hz x hx hx'
  have hh : ‖x‖ ≤ R + 4*b := by
    linarith only [norm_sub_norm_le x (base z),base_le z,hd _ hz,hx']
  rw [hf x hh,hg x hh]
  exact ha z hz x hx hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
