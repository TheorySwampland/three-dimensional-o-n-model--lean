module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Local
import Mathlib.Tactic.FieldSimp

/-! Operators on one hole keep the coefficients that ignore the other hole. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection

open Critical (Spacing)
open Filter Matrix
open UniqueCFT.Entropy (weight_nonneg)
open Scaling.Equator.Plane (Bit data sample)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits onRegion)
open Scaling.Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact (planePosition)
open Hole (Reading)
open Hole.Assembly (divide divide_apply divide_rest divide_hole agree)
open Law (Words root reference)
open scoped Topology ComplexConjugate

local notation "Bits" => UniqueCFT.Entropy.Pattern

variable (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)

theorem root_symm : root a X Y hd = root a Y X hd.symm := by
  refine Subtype.ext (funext fun p => PiLp.ext fun w => ?_)
  change (√(reference a X Y p w) : ℂ) = (√(reference a Y X p w) : ℂ)
  rw [Law.reference_symm]

theorem slots_symm (D : Set ℂ) : slots V a X Y hd D = slots V a Y X hd.symm D := by
  simp only [slots, root_symm a X Y hd]

variable {V a X Y hd}

theorem side_outside {U : Ultrafilter ℕ} (hv : (V : Filter Index) ≤ mesh U) {b : ℕ → Reading}
    (h : ∀ᶠ i in U, ∀ k ∈ (b i).s, planePosition (a i) k.1 ∉ Y) :
    Law.Outside V a Y (fun p => (b p.1).wave p) := by
  filter_upwards [(Rows.first hv).eventually h] with p hp x y he
  by_cases hs : (b p.1).s ⊆ Patch.total p
  · simp only [Reading.wave, dite_eq_left hs]
    refine congrArg (b p.1).f (funext fun k => ?_)
    exact agree.mp he ⟨k.val, hs k.property⟩ fun hk =>
      hp k.val k.property ((Law.mem_bits a Y p k.val).mp hk).2
  · simp only [Reading.wave, dite_eq_right hs]

theorem op_slot {D : Set ℂ} {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a D f) {x : H V} (hx : x ∈ slots V a X Y hd D) :
    Law.op V f hf x ∈ slots V a X Y hd D := by
  obtain ⟨ξ, c, hc, rfl⟩ := hx
  refine ⟨Ultra.act (Law.seq f hf) ξ, fun p w => (f p w : ℂ) * c p w, ?_,
    (Ultra.operator_vector V _ ξ).symm⟩
  filter_upwards [hc, ho] with p hp hp'
  refine ⟨fun u v he => ?_, fun w => ?_⟩
  · exact congrArg₂ (· * ·) (congrArg Complex.ofReal (hp' u v he)) (hp.1 u v he)
  · change (Law.row f p (ξ.val p)).ofLp w = _
    rw [Law.row_apply, hp.2 w, mul_assoc]

theorem op_local {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) {f : Law.FunctionSpace} (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a Y f) : Commute (Law.op V f hf) (Ultra.operator V Z) := by
  have hcomm : ∀ᶠ p in V, Commute (Law.row f p) (Z.val p) := by
    filter_upwards [hz, hq, ho] with p hp hs h
    obtain ⟨ht, T, hT⟩ := hp
    rw [hT]
    refine Law.row_commute f p ht (fun x y he => h x y ?_) T
    exact agree.mpr fun i hi => agree.mp he i fun hi' => hi (hs hi')
  let B : Ultra.operators Wave.Layer := ⟨fun p => Law.row f p * Z.val p, by
    obtain ⟨C, hC⟩ := Z.property
    exact ⟨C, fun p => ((Law.row f p).opNorm_comp_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (Law.norm_row f hf p)).trans (hC p))⟩⟩
  have h₁ : Ultra.operator V B = Law.op V f hf * Ultra.operator V Z :=
    Ultra.operator_mul V (.of_forall fun _ => rfl)
  have h₂ : Ultra.operator V B = Ultra.operator V Z * Law.op V f hf :=
    Ultra.operator_mul V (hcomm.mono fun _ h => h.eq)
  exact h₁.symm.trans h₂

section Row

variable {α : Type} [DecidableEq α] {s D : Finset α}

private def put (hs : s ⊆ D) (w : Bits D) (u : Bits s) : Bits D := (divide hs).symm (rest s w, u)

private theorem put_hole (hs : s ⊆ D) (w : Bits D) (u : Bits s) (i : ↥D) (hi : i.val ∈ s) :
    put hs w u i = u ⟨i.val, hi⟩ :=
  congrFun (divide_hole hs (rest s w) u) ⟨i.val, hi⟩

private theorem put_rest (hs : s ⊆ D) (w : Bits D) (u : Bits s) (i : ↥D) (hi : i.val ∉ s) :
    put hs w u i = w i :=
  agree.mp (divide_rest hs (rest s w) u) i hi

private theorem region_apply (hs : s ⊆ D) (T : Matrix (Bits s) (Bits s) ℂ)
    (v : EuclideanSpace ℂ (Bits D)) (w : Bits D) :
    (onRegion hs T v).ofLp w = ∑ u, T (restrictBits hs w) u * v (put hs w u) := by
  rw [onRegion, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    ← (divide hs).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (rest s w)]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.of_apply, divide_rest, divide_hole, Matrix.one_apply_eq, mul_one]
    rfl
  · intro z _ hz
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Matrix.of_apply, divide_rest, Matrix.one_apply_ne hz.symm, mul_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Row

private theorem ratio {p : Index} {s : Finset Bit} (hs : s ⊆ Patch.total p) (hY : s ⊆ Law.bits a Y p)
    (w : Words p) (u : Bits s) :
    reference a X Y p (put hs w u) / reference a X Y p w =
      UniqueCFT.Entropy.weight (data (sample p.2.1)) (rest (Law.bits a X p) (put hs w u)) /
        UniqueCFT.Entropy.weight (data (sample p.2.1)) (rest (Law.bits a X p) w) := by
  have h₁ : rest (Law.bits a Y p) (put hs w u) = rest (Law.bits a Y p) w :=
    agree.mpr fun i hi => put_rest hs w u i fun h => hi (hY h)
  have h₂ : rest (Law.bits a X p ∪ Law.bits a Y p) (put hs w u) =
      rest (Law.bits a X p ∪ Law.bits a Y p) w :=
    agree.mpr fun i hi => put_rest hs w u i fun h => hi (Finset.mem_union_right _ (hY h))
  have p₁ := (weight_rest_pos p (Law.bits a X p) w).ne'
  have p₂ := (weight_rest_pos p (Law.bits a Y p) w).ne'
  have p₃ := (weight_rest_pos p (Law.bits a X p ∪ Law.bits a Y p) w).ne'
  unfold reference Law.splitWeight
  rw [h₁, h₂]
  field_simp

include hd in
private theorem row_slot {p : Index} {s : Finset Bit} (hs : s ⊆ Patch.total p)
    (hY : s ⊆ Law.bits a Y p) (T : Matrix (Bits s) (Bits s) ℂ) {f : Words p → ℂ}
    (hf : ignores a X p f) {v : Wave.Layer p} (hv : ∀ w, v w = f w * (root a X Y hd).val p w) :
    ∃ g : Words p → ℂ, ignores a X p g ∧
      ∀ w, (onRegion hs T v).ofLp w = g w * (root a X Y hd).val p w := by
  let μ := data (sample p.2.1)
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
    have hroot : (r w u : ℂ) * (root a X Y hd).val p w = (root a X Y hd).val p (put hs w u) := by
      rw [Law.root_apply, Law.root_apply, ← Complex.ofReal_mul]
      change ((√_ * √_ : ℝ) : ℂ) = _
      rw [← ratio hs hY, ← Real.sqrt_mul (div_nonneg (Law.reference_nonneg ..) (Law.reference_nonneg ..)),
        div_mul_cancel₀ _ (reference_pos a X Y p w).ne']
    rw [hv, ← hroot]
    ring

/-- A bounded family of matrices on Y maps coefficients ignoring X to
coefficients ignoring X. -/
theorem local_slot {Q : Patch} {Z : Ultra.operators Wave.Layer} (hz : Wave.On V Q Z)
    (hq : ∀ᶠ p in V, Q.bits p ⊆ Law.bits a Y p) {x : H V} (hx : x ∈ slots V a X Y hd X) :
    Ultra.operator V Z x ∈ slots V a X Y hd X := by
  classical
  obtain ⟨ξ, f, hf, rfl⟩ := hx
  have h (p : Index) : ∃ g : Words p → ℂ,
      ((∃ hs : Q.bits p ⊆ Patch.total p, ∃ T : Matrix (Q.space p) (Q.space p) ℂ, Z.val p = onRegion hs T) ∧
        Q.bits p ⊆ Law.bits a Y p ∧ ignores a X p (f p) ∧
          ∀ w, ξ.val p w = f p w * (root a X Y hd).val p w) →
      ignores a X p g ∧ ∀ w, (Ultra.act Z ξ).val p w = g w * (root a X Y hd).val p w := by
    by_cases hp : (∃ hs : Q.bits p ⊆ Patch.total p, ∃ T : Matrix (Q.space p) (Q.space p) ℂ,
        Z.val p = onRegion hs T) ∧ Q.bits p ⊆ Law.bits a Y p ∧ ignores a X p (f p) ∧
          ∀ w, ξ.val p w = f p w * (root a X Y hd).val p w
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Intersection
