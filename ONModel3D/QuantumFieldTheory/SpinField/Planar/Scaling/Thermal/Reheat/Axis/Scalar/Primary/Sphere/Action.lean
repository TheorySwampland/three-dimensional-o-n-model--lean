module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Level

/-! The dilation between physical fields becomes an exact radial power
at a scale-fixed field. Translation places the insertion at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Stress.Insertion.Radial (magnify)
open Infrared (zoom)
open scoped Topology

def Follows (Q : FieldLaw 2) (A A' : ScalarEntries) (r : ℝ) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) →
    A' n l y x = r^3 * (Real.sqrt (profile Q r))⁻¹ ^ n * A n l (r • y) (r • x)

def Translates (A : ScalarEntries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ u : Point 2,
    A n l (fun i => y i + u) (x + u) = A n l y x

theorem rescaled_of_follows {Q : FieldLaw 2} {r : ℝ} {F F' : Entries}
    (h : ∀ i j, Follows Q (fun n l y x => F n l y i j x)
      (fun n l y x => F' n l y i j x) r) : Rescaled Q r F F' := by
  intro p i j x hx
  exact h i j p.label p.position x hx

theorem scaled_of_follows {Q : FieldLaw 2} {A : ScalarEntries} {Δ : ℝ}
    (hp : ∀ r > (0 : ℝ), profile Q r = r ^ (-2 * Δ)) (ht : Translates A)
    (ha : ∀ r > (0 : ℝ), Follows Q A A r) : Scaled Δ A := by
  intro n l y x hi r hr
  have hi' : Function.Injective (Fin.cons (r • x : Point 2) (r • y)) := by
    have he : (Fin.cons (r • x) (r • y) : Config 2 (n + 1)) =
        fun j => r • (Fin.cons x y : Config 2 (n + 1)) j := by
      funext i
      cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply]
    rw [he]
    exact fun _ _ he => hi (smul_right_injective _ hr.ne' he)
  have hcenter := ht l (r • y) (r • x) hi' (-(r • x))
  have hpos : (fun i => (r • y) i + -(r • x)) = magnify r (x,y) := by
    funext i
    change r • y i + -(r • x) = r • (y i - x)
    rw [smul_sub, sub_eq_add_neg]
  rw [hpos, add_neg_cancel] at hcenter
  have hfactor : (Real.sqrt (profile Q r))⁻¹ = r ^ Δ := by
    rw [hp r hr, Real.sqrt_eq_rpow, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    congr 1
    ring
  rw [ha r hr l y x hi, ← hcenter, hfactor, ← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_natCast r 3, ← Real.rpow_add hr,
    show ((3 : ℕ) : ℝ) + Δ * n = (n : ℝ) * Δ + 3 by
      push_cast
      ring]

private theorem profile_of_scales {S : LatticeFamily} {Q : FieldLaw 2} {η c C Δ : ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hs : Scales Q Δ) {r : ℝ} (hr : 0 < r) :
    profile Q r = r ^ (-2 * Δ) := by
  have ho := hg.orbit hη hc hC hS hQ
  have hz := hg.action_zero hη hc hS hQ
  obtain ⟨b, a, z, h⟩ := hQ
  rw [action, Reheat.flow, Real.exp_zero] at hz
  have hl : HasFieldLimit atTop (fun _ : ℕ => zoom Q (profile Q) 1) Q := by
    rw [hz]
    refine ⟨tendsto_const_nhds, fun n f => ?_⟩
    have hf := (h.field.2 n f).1
    exact ⟨hf, fun _ => hf, tendsto_const_nhds⟩
  exact ho.tests.profile_scale (s := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    hl (h.profile_one hS hg hη hc) hs hr

theorem scaled {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2} {η c C Δ : ℝ}
    {A : ∀ R : FieldLaw 2, R ∈ K → ScalarEntries}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ K ∩ family S) (hs : Scales Q Δ) (ht : Translates (A Q hQ.1))
    (ha : ∀ r > (0 : ℝ), ∀ hR : action (Real.log r) Q ∈ K,
      Follows Q (A Q hQ.1) (A (action (Real.log r) Q) hR) r) :
    Scaled Δ (A Q hQ.1) := by
  refine scaled_of_follows (fun r hr => profile_of_scales hS hg hη hc hC hQ.2 hs hr) ht ?_
  intro r hr
  have hf := hg.fixed_of_scales hη hc hC hS hQ.2 hs (Real.log r)
  have hR : action (Real.log r) Q ∈ K := by rw [hf]; exact hQ.1
  have he : (⟨action (Real.log r) Q, hR⟩ : K) = ⟨Q, hQ.1⟩ := Subtype.ext hf
  have hA : A (action (Real.log r) Q) hR = A Q hQ.1 :=
    congrArg (fun R : K => A R R.property) he
  have hfollow : Follows Q (A Q hQ.1) (A (action (Real.log r) Q) hR) r := ha r hr hR
  rwa [hA] at hfollow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
