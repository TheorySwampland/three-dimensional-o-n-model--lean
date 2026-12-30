module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Local
import Mathlib.Tactic.FieldSimp

/-! A matrix acting on the opposite hole preserves each space of
one-sided coefficients for the conditional product at that row. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection

open Critical (Spacing)
open Filter Matrix
open Equator.Plane (Bit data)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest restrictBits onRegion)
open Planar.Recovery.Plane.Hole.Assembly (agree)
open Law (Words root reference)
open Planar.Recovery.Plane.Arm.Intersection (put put_rest put_hole region_apply)
open scoped Topology ComplexConjugate

export Planar.Recovery.Plane.Arm.Intersection (side_outside op_local)

local notation "Bits" => UniqueCFT.Entropy.Pattern

variable (β : ℕ → Length.Band) (V : Ultrafilter Index) (a : ℕ → Spacing)
    (X Y : Set ℂ) (hd : Disjoint X Y)

theorem root_symm : root β a X Y hd = root β a Y X hd.symm := by
  refine Subtype.ext (funext fun p => PiLp.ext fun w => ?_)
  change (√(reference β a X Y p w) : ℂ) = (√(reference β a Y X p w) : ℂ)
  rw [Law.reference_symm]

theorem slots_symm (D : Set ℂ) : slots β V a X Y hd D = slots β V a Y X hd.symm D := by
  simp only [slots, root_symm β a X Y hd]

variable {β V a X Y hd}

theorem op_slot {D : Set ℂ} {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a D f) {x : H V} (hx : x ∈ slots β V a X Y hd D) :
    Law.op V f hf x ∈ slots β V a X Y hd D := by
  obtain ⟨ξ, c, hc, rfl⟩ := hx
  refine ⟨Ultra.act (Law.seq f hf) ξ, fun p w => (f p w : ℂ) * c p w, ?_,
    (Ultra.operator_vector V _ ξ).symm⟩
  filter_upwards [hc, ho] with p hp hp'
  refine ⟨fun u v he => ?_, fun w => ?_⟩
  · exact congrArg₂ (· * ·) (congrArg Complex.ofReal (hp' u v he)) (hp.1 u v he)
  · change (Law.row f p (ξ.val p)).ofLp w = _
    rw [Law.row_apply, hp.2 w, mul_assoc]

private theorem ratio {p : Index} {s : Finset Bit} (hs : s ⊆ Patch.total p) (hY : s ⊆ Law.bits a Y p)
    (w : Words p) (u : Bits s) :
    reference β a X Y p (put hs w u) / reference β a X Y p w =
      UniqueCFT.Entropy.weight (data (sample (β p.1) p.2.1)) (rest (Law.bits a X p) (put hs w u)) /
        UniqueCFT.Entropy.weight (data (sample (β p.1) p.2.1)) (rest (Law.bits a X p) w) := by
  have h₁ : rest (Law.bits a Y p) (put hs w u) = rest (Law.bits a Y p) w :=
    agree.mpr fun i hi => put_rest hs w u i fun h => hi (hY h)
  have h₂ : rest (Law.bits a X p ∪ Law.bits a Y p) (put hs w u) =
      rest (Law.bits a X p ∪ Law.bits a Y p) w :=
    agree.mpr fun i hi => put_rest hs w u i fun h => hi (Finset.mem_union_right _ (hY h))
  have p₁ := (weight_rest_pos β p (Law.bits a X p) w).ne'
  have p₂ := (weight_rest_pos β p (Law.bits a Y p) w).ne'
  have p₃ := (weight_rest_pos β p (Law.bits a X p ∪ Law.bits a Y p) w).ne'
  unfold reference Law.splitWeight
  rw [h₁, h₂]
  field_simp

include hd in
private theorem row_slot {p : Index} {s : Finset Bit} (hs : s ⊆ Patch.total p)
    (hY : s ⊆ Law.bits a Y p) (T : Matrix (Bits s) (Bits s) ℂ) {f : Words p → ℂ}
    (hf : ignores a X p f) {v : Wave.Layer p} (hv : ∀ w, v w = f w * (root β a X Y hd).val p w) :
    ∃ g : Words p → ℂ, ignores a X p g ∧
      ∀ w, (onRegion hs T v).ofLp w = g w * (root β a X Y hd).val p w := by
  let μ := data (sample (β p.1) p.2.1)
  let r (w : Words p) (u : Bits s) := √(UniqueCFT.Entropy.weight μ (rest (Law.bits a X p) (put hs w u)) /
    UniqueCFT.Entropy.weight μ (rest (Law.bits a X p) w))
  refine ⟨fun w => ∑ u, T (restrictBits hs w) u * (f (put hs w u) * (r w u : ℂ)), ?_, fun w => ?_⟩
  · intro x y he
    have hsX (i : Bit) (hi : i ∈ s) : i ∉ Law.bits a X p := fun h =>
      Finset.disjoint_left.mp (Law.bits_disjoint a X Y p hd) h (hY hi)
    have hr : restrictBits hs x = restrictBits hs y :=
      funext fun i => agree.mp he ⟨i.val, hs i.property⟩ (hsX i.val i.property)
    refine Finset.sum_congr rfl fun u _ => ?_
    have hp : rest (Law.bits a X p) (put hs x u) = rest (Law.bits a X p) (put hs y u) := by
      refine agree.mpr fun i hi => ?_
      by_cases h : i.val ∈ s
      · rw [put_hole hs x u i h, put_hole hs y u i h]
      · rw [put_rest hs x u i h, put_rest hs y u i h, agree.mp he i hi]
    simp only [r, hr, hf _ _ hp, hp, he]
  · rw [region_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hroot : (r w u : ℂ) * (root β a X Y hd).val p w = (root β a X Y hd).val p (put hs w u) := by
      rw [Law.root_apply, Law.root_apply, ← Complex.ofReal_mul]
      change ((√_ * √_ : ℝ) : ℂ) = _
      rw [← ratio hs hY, ← Real.sqrt_mul (div_nonneg (Law.reference_nonneg ..) (Law.reference_nonneg ..)),
        div_mul_cancel₀ _ (reference_pos β a X Y p w).ne']
    rw [hv, ← hroot]
    ring

/-- A bounded family of matrices on Y maps coefficients ignoring X to
coefficients ignoring X. -/
theorem local_slot {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) {x : H V} (hx : x ∈ slots β V a X Y hd X) :
    Ultra.operator V Z x ∈ slots β V a X Y hd X := by
  classical
  obtain ⟨ξ, f, hf, rfl⟩ := hx
  have h (p : Index) : ∃ g : Words p → ℂ,
      ((∃ hs : Q.bits p ⊆ Patch.total p, ∃ T : Matrix (Q.space p) (Q.space p) ℂ, Z.val p = onRegion hs T) ∧
        Q.bits p ⊆ Law.bits a Y p ∧ ignores a X p (f p) ∧
          ∀ w, ξ.val p w = f p w * (root β a X Y hd).val p w) →
      ignores a X p g ∧ ∀ w, (Ultra.act Z ξ).val p w = g w * (root β a X Y hd).val p w := by
    by_cases hp : (∃ hs : Q.bits p ⊆ Patch.total p, ∃ T : Matrix (Q.space p) (Q.space p) ℂ,
        Z.val p = onRegion hs T) ∧ Q.bits p ⊆ Law.bits a Y p ∧ ignores a X p (f p) ∧
          ∀ w, ξ.val p w = f p w * (root β a X Y hd).val p w
    · obtain ⟨⟨hs, T, hT⟩, hY, hf', hv⟩ := hp
      obtain ⟨g, hg, hg'⟩ := row_slot hs hY T hf' hv
      refine ⟨g, fun _ => ⟨hg, fun w => ?_⟩⟩
      rw [Ultra.act_apply, hT]
      exact hg' w
    · exact ⟨0, fun h => (hp h).elim⟩
  choose g hg using h
  refine ⟨Ultra.act Z ξ, g, ?_, (Ultra.operator_vector V Z ξ).symm⟩
  filter_upwards [hz, hq, hf] with p h₁ h₂ h₃
  exact hg p ⟨h₁, h₂, h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection
