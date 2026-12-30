module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Change
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Invariant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Envelope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The comparison of adjacent nets on one mesh, read in the unit of another
mesh with a fixed ratio. The family is invariant under the change of unit,
and the magnetic units differ by a bounded factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress (position)
open Read (Apart)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {U q γ ρ η c C : ℝ}

theorem apart_mono {n : ℕ} {ρ ρ' : ℝ} {y : Config 2 n} (h : Apart ρ y) (hle : ρ' ≤ ρ) :
    Apart ρ' y :=
  ⟨fun i => (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (h.1 i),
    fun i j hij => (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (h.2 i j hij)⟩

theorem apart_smul {n : ℕ} {y : Config 2 n} {r : ℝ} (hr : 0 < r) (h : Apart ρ y) :
    Apart (r*ρ) (r • y) := by
  constructor
  · intro i
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hr.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.1 i) hr.le
  · intro i j hij
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.2 i j hij) hr.le

theorem zoomMesh_val {r : ℝ} (hr : 0 < r) (a : Spacing) : (zoomMesh r hr a).val = r⁻¹ * a.val := rfl

theorem profile_bounded (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) {s : ℝ} (hs : 0 < s) : ∃ G : ℝ, 0 ≤ G ∧ ∀ Q ∈ family S, profile Q s ≤ G := by
  obtain ⟨B,hB,h⟩ := Axis.envelope hS hg hη hc hC
  refine ⟨2*(B*(1+s^2)/s^2),by positivity,fun Q hQ => ?_⟩
  rw [Axis.component Q hs]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h Q hQ s hs

theorem level_change (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) {r : ℝ} (hr : 0 < r)
    (hρ : 0 < ρ) (N : ℕ) : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
      ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
        Realization S b (zoomMesh r hr ∘ a) z Q → ∀ᶠ k in atTop, ∀ (s : ℕ → ℝ) (n m : ℕ),
          Adjacent s n m → s n = fraction j → meshRadius (a k) ≤ n → n ≤ 2 * meshRadius (a k) →
          ∀ (i t : Fin 3) (M : ℕ), M ≤ N → ∀ (l : Fin M → Fin 2) (w : Fin M → Site),
            Apart ρ (position (zoomMesh r hr (a k)) ∘ w) →
            |entry (b k) (z k) (d.cell (b k) m (s m) i t) l w -
              entry (b k) (z k) (d.cell (b k) n (s n) i t) l w| ≤
                (zoomMesh r hr (a k)).val^3 * e j := by
  have hr' : 0 < r⁻¹ := inv_pos.mpr hr
  obtain ⟨B,e,hB,he,hes,hmain⟩ := d.change_entry h hU hq hγ hg hη hc hC
    (ρ := min (r*ρ) (1/8)) (by positivity) (min_le_right _ _)
  obtain ⟨G,hG,hprof⟩ := profile_bounded hS hg hη hc hC hr'
  let A := (max 1 (Real.sqrt G))^N * (max 1 B)^N * r^3
  have hA : 0 ≤ A := by positivity
  refine ⟨fun j => A * e j,fun j => mul_nonneg hA (he j),hes.mul_left _,?_⟩
  filter_upwards [hmain] with j hj Q hQ b a z hreal
  have hp : 0 < profile Q r⁻¹ := (hreal.strict hS hg hη hc hC).positive _ hr'
  have hmesh : zoomMesh r⁻¹ hr' ∘ (zoomMesh r hr ∘ a) = a := funext fun k => Subtype.ext (by
    change r⁻¹⁻¹ * (r⁻¹ * (a k).val) = (a k).val
    field_simp)
  have hd := hreal.dilate hS hg hη hc hr' hp
  rw [hmesh] at hd
  have hQ' : Infrared.zoom Q (profile Q) r⁻¹ ∈ K := by
    have := hKi Q hQ (Real.log r⁻¹)
    rwa [action,flow,Real.exp_log hr'] at this
  filter_upwards [hj _ hQ' b a _ hd] with k hk s n m hs hsj hn hn' i t M hM l w hw
  have hpos : position (a k) ∘ w = r • (position (zoomMesh r hr (a k)) ∘ w) := by
    funext i x
    change (a k).val * (w i x : ℝ) = r * (r⁻¹ * (a k).val * (w i x : ℝ))
    field_simp
  have hw' : Apart (min (r*ρ) (1/8)) (position (a k) ∘ w) := by
    rw [hpos]
    exact apart_mono (apart_smul hr hw) (min_le_left _ _)
  have hh := hk s n m hs hsj hn hn' i t M l w hw'
  have hunit (W : SpinConfiguration 2 → ℝ) : entry (b k) (z k) W l w =
      (Real.sqrt (profile Q r⁻¹))^M * entry (b k) (zoomUnit (z k) hp) W l w := by
    unfold entry
    rw [← mul_assoc,← mul_pow]
    congr 2
    change (z k).val = Real.sqrt _ * ((Real.sqrt _)⁻¹ * (z k).val)
    rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hp).ne']
  rw [hunit,hunit,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) M)]
  have h₁ : (Real.sqrt (profile Q r⁻¹))^M ≤ (max 1 (Real.sqrt G))^N :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt (hprof Q (hK hQ))).trans
      (le_max_right _ _)) M).trans (pow_le_pow_right₀ (le_max_left _ _) hM)
  have h₂ : B^M ≤ (max 1 B)^N := (pow_le_pow_left₀ hB (le_max_right _ _) M).trans
    (pow_le_pow_right₀ (le_max_left _ _) hM)
  have ha₃ : 0 ≤ (a k).val^3 * e j := mul_nonneg (pow_nonneg (a k).property.le 3) (he j)
  refine (mul_le_mul h₁ (hh.trans (mul_le_mul_of_nonneg_right h₂ ha₃)) (abs_nonneg _)
    (by positivity)).trans_eq ?_
  rw [zoomMesh_val]
  unfold A
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
