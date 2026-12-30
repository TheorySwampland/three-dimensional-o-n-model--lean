module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The values of consecutive levels, and of one level on two meshes with a
ratio below two, differ by a summable amount. The bound is uniform in the
law, the outer points and the components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress (position)
open Read (Apart Row)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ ρ η c C r r' : ℝ}

/-- All values at two zooms and two levels differ by at most the bound. -/
def Differ (S : LatticeFamily) (K : Set (FieldLaw 2)) (ρ : ℝ) (N : ℕ) (r r' : ℝ) (hr : 0 < r)
    (hr' : 0 < r') (j j' : ℕ) (e : ℝ) : Prop :=
  ∀ Q ∈ K, ∀ n ≤ N, ∀ (l : Fin n → Fin 2) (y : Config 2 n), Apart (2*ρ) y → ∀ (i t : Fin 3)
    (V V' : ℝ), d.Level S Q r hr j l y i t V → d.Level S Q r' hr' j' l y i t V' → |V' - V| ≤ e

variable (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K)
include h hU hq hγ hS hg hη hc hC hK hKi

theorem differ_step (hr : 0 < r) (hρ : 0 < ρ) (N : ℕ) : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧
    Summable e ∧ ∀ᶠ j in atTop, d.Differ S K ρ N r r hr hr j (j+1) (e j) := by
  obtain ⟨e,he,hes,hmain⟩ := d.level_change h hU hq hγ hS hg hη hc hC hK hKi hr hρ N
  refine ⟨e,he,hes,?_⟩
  filter_upwards [hmain] with j hj Q hQ n hn l y hy i t V V' hV hV'
  obtain ⟨s⟩ := exists_row (hK hQ) y
  let a := netMesh r hr ∘ s.a
  have hz : zoomMesh r hr ∘ a = s.a := funext fun k => zoom_netMesh hr (s.a k)
  have hreal : Realization S s.b (zoomMesh r hr ∘ a) s.z Q := by rw [hz]; exact s.real
  have hfine := mesh_vanishing hr hreal.fine
  refine le_of_tendsto ((hV'.on_row d s).sub (hV.on_row d s)).abs ?_
  filter_upwards [hj Q hQ s.b a s.z hreal,s.apart hρ hy,
    (meshRadius_tendsto hfine).eventually_ge_atTop j] with k hk hap hjk
  have hu : (zoomMesh r hr (a k)) = s.a k := zoom_netMesh hr (s.a k)
  have hh := hk (schedule (a k)) (level (a k) j) (level (a k) (j+1)) (adjacent (a k) j)
    (schedule_at _ _) (Nat.le_add_right _ _) (by unfold level; omega) i t n hn l (s.w k)
    (by rw [hu]; exact hap)
  rw [schedule_at,schedule_at,hu] at hh
  have hp : 0 < (s.a k).val^3 := pow_pos (s.a k).property 3
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact hh

omit h hU hq hγ hS hg hη hc hC hK hKi in
private theorem radii {a : ℕ → Spacing} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (hle : r' ≤ r)
    (hlt : r < 2*r') (ha : Vanishing a) : ∀ᶠ k in atTop,
      meshRadius (netMesh r hr (a k)) ≤ meshRadius (netMesh r' hr' (a k)) ∧
      meshRadius (netMesh r' hr' (a k)) ≤ 2 * meshRadius (netMesh r hr (a k)) := by
  have hd : Tendsto (fun k => (a k).val⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ha,.of_forall fun k => (a k).property⟩)
  have hval {x : ℝ} (hx : 0 < x) (k : ℕ) : (netMesh x hx (a k)).val = x * (a k).val := by
    change x⁻¹⁻¹ * (a k).val = _
    rw [inv_inv]
  have hsmall {x : ℝ} (hx : 0 < x) : ∀ᶠ k in atTop, (netMesh x hx (a k)).val ≤ 1 := by
    have h₁ := Tendsto.const_mul x (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha)
    rw [mul_zero] at h₁
    filter_upwards [h₁.eventually_le_const one_pos] with k hk
    rwa [hval]
  have hgap : 0 < 2/r - 1/r' := by
    rw [sub_pos,div_lt_div_iff₀ hr' hr]
    linarith
  filter_upwards [hsmall hr,hsmall hr',hd.eventually_ge_atTop (2/(2/r - 1/r'))] with k h₁ h₂ h₃
  have hi : 0 < (a k).val⁻¹ := inv_pos.mpr (a k).property
  rw [meshRadius_eq_floor h₁,meshRadius_eq_floor h₂,hval,hval,mul_inv,mul_inv]
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_right (inv_anti₀ hr' hle) hi.le)
  · have h₄ := Nat.lt_floor_add_one (r⁻¹ * (a k).val⁻¹)
    have h₅ : (⌊r'⁻¹ * (a k).val⁻¹⌋₊ : ℝ) ≤ r'⁻¹ * (a k).val⁻¹ := Nat.floor_le (by positivity)
    have h₆ := (div_le_iff₀ hgap).mp h₃
    have h₇ : (⌊r'⁻¹ * (a k).val⁻¹⌋₊ : ℝ) ≤ 2 * (⌊r⁻¹ * (a k).val⁻¹⌋₊ : ℝ) := by
      have h₈ : (a k).val⁻¹ * (2/r - 1/r') = 2*(r⁻¹ * (a k).val⁻¹) - r'⁻¹ * (a k).val⁻¹ := by
        rw [div_eq_mul_inv,one_div]
        ring
      rw [h₈] at h₆
      linarith
    exact_mod_cast h₇

theorem differ_ratio (hr : 0 < r) (hr' : 0 < r') (hle : r' ≤ r) (hlt : r < 2*r') (hρ : 0 < ρ)
    (N : ℕ) : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
      ∀ᶠ j in atTop, d.Differ S K ρ N r r' hr hr' j j (e j) := by
  obtain ⟨e,he,hes,hmain⟩ := d.level_change h hU hq hγ hS hg hη hc hC hK hKi hr hρ N
  refine ⟨e,he,hes,?_⟩
  filter_upwards [hmain] with j hj Q hQ n hn l y hy i t V V' hV hV'
  obtain ⟨s⟩ := exists_row (hK hQ) y
  let a := netMesh r hr ∘ s.a
  let a' := netMesh r' hr' ∘ s.a
  have hz : zoomMesh r hr ∘ a = s.a := funext fun k => zoom_netMesh hr (s.a k)
  have hreal : Realization S s.b (zoomMesh r hr ∘ a) s.z Q := by rw [hz]; exact s.real
  have hfine := mesh_vanishing hr hreal.fine
  refine le_of_tendsto ((hV'.on_row d s).sub (hV.on_row d s)).abs ?_
  filter_upwards [hj Q hQ s.b a s.z hreal,s.apart hρ hy,
    (meshRadius_tendsto hfine).eventually_ge_atTop j,radii hr hr' hle hlt s.real.fine]
    with k hk hap hjk hrad
  have hu : (zoomMesh r hr (a k)) = s.a k := zoom_netMesh hr (s.a k)
  have hadj : Adjacent (fun _ => fraction j) (level (a k) j) (level (a' k) j) := by
    refine ⟨level_pos _ _,Nat.add_le_add_right hrad.1 _,?_,fraction_pos j,fraction_le j,le_rfl,?_⟩
    · change meshRadius (netMesh r' hr' (s.a k)) + j ≤ 2 * (meshRadius (netMesh r hr (s.a k)) + j)
      omega
    · linarith [fraction_pos j]
  have hh := hk (fun _ => fraction j) (level (a k) j) (level (a' k) j) hadj rfl
    (Nat.le_add_right _ _) (by unfold level; omega) i t n hn l (s.w k) (by rw [hu]; exact hap)
  rw [hu] at hh
  have hp : 0 < (s.a k).val^3 := pow_pos (s.a k).property 3
  rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
