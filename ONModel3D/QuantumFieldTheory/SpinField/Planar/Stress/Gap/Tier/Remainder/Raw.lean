module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.OrbitData

/-! # Inputs from the original two-point function

The differentiated entries below belong to the original kernel. All
half turns, the normalization of the second slot and the reflection
inequality for the residual translations are constructed later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The translation generator paired with a displacement. -/
def shift (A : Action E) (u : Space) : Module.End ℝ E :=
  u 0 • A.P 0 + u 1 • A.P 1 + u 2 • A.P 2

/-- Data of an original primary two-point function on the algebraic tower.
Only a first-order growth estimate is used at the spin-two endpoint. -/
structure Raw (A : Action E) (U : Submodule ℝ E) (J : Space → Module.End ℝ E)
    (H : ℝ → Form E) (m : ℕ) (d : ℝ) where
  orbit : OrbitData A U J m d
  G : Space → Form E
  L : Space → Module.End ℝ E
  orient : Fin 3 → E ≃ₗ[ℝ] E
  last : ∀ x, orient 2 x = x
  oriented : ∀ i, ∀ x ∈ sector A U m d, orient i x ∈ sector A U m d
  plane : ∀ i, ∀ t : ℝ, 0 < t → ∀ x ∈ sector A U m d,
    G (t • basis i) x (J (basis i) x) = H t (orient i x) (orient i x)
  positive : ∀ a, Normal a → ∀ x ∈ isotype A m d, 0 ≤ G a x (J a x)
  exchange : ∀ z ≠ 0, ∀ x y, G (-z) x y = G z y x
  reflect : ∀ a, Normal a → ∀ z ≠ 0, ∀ x y, G (-(turn a z)) (J a x) (J a y) = G z x y
  stable : ∀ u, ∀ x ∈ isotype A m d, L u x ∈ isotype A m d
  commute : ∀ u i, ∀ x ∈ isotype A m d, L u (A.T i x) = A.T i (L u x)
  mirror : ∀ a, Normal a → ∀ u, ∀ x ∈ isotype A m d,
    J a (L u x) = -L (turn a u) (J a x)
  analytic : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0,
    AnalyticAt ℝ (fun w => G w x y) z
  derivative : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0, ∀ u,
    fderiv ℝ (fun w => G w x y) z u = G z (shift A u x + L u x) y
  special : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0, ∀ u,
    G z (shift A u x) y =
      2/‖z‖ * (G z (tangent A z u x) y - d * ⟪normal z,u⟫_ℝ * G z x y)
  tangent_symm : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0, ∀ u,
    G z (tangent A z u x) y = G z x (tangent A z u y)
  axial_skew : ∀ x ∈ isotype A m d, ∀ y ∈ isotype A m d, ∀ z ≠ 0,
    G z (axis A z x) y = -G z x (axis A z y)
  rough : m = 4 → d = 3 → ∀ x ∈ sector A U m d, ∀ y ∈ sector A U m d,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ∀ u : Space,
      |G z (L u x) y| ≤ C * (1 + ‖z‖ ^ (-(7:ℝ))) * ‖u‖

namespace Raw

variable {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {m : ℕ} {d : ℝ} {a z : Space} {x y : E}
    (R : Raw A U J H m d)

theorem law : Law (isotype A m d) R.G (shift A) R.L (rotation A m) (tangent A) d :=
  ⟨R.analytic,R.derivative,fun z _ _ hy => rotation_closed R.orbit.law m z hy,
    R.special,R.tangent_symm⟩

include R in
theorem index (hy : y ∈ isotype A m d) :
    Nonempty (Angular (isotype A m d) (rotation A m) (tangent A) y) := by
  obtain ⟨B,hb⟩ := R.orbit.radial
  obtain ⟨V,hy,hle,hfin,hv⟩ := R.orbit.cover y hy
  exact angular R.orbit.law hb hv (fun _ h => (mem_isotype.mp (hle h)).2) R.orbit.spin hle hy

include R in
theorem intertwine (hy : y ∈ isotype A m d) (hz : z ≠ 0) (u : Space) :
    rotation A m z (along A u y) = along A (turn (normal z) u) (rotation A m z y) := by
  obtain ⟨B,hb⟩ := R.orbit.radial
  obtain ⟨V,hy,hle,hfin,hv⟩ := R.orbit.cover y hy
  exact conjugation R.orbit.law hb hv (fun _ h => (mem_isotype.mp (hle h)).2) R.orbit.spin
    (normal_length hz) u hy

theorem original_skew (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) (u : Space) :
    R.G z (along A u x) y = -R.G z x (along A (turn (normal z) u) y) := by
  have hr := R.tangent_symm _ hx _ hy _ hz (axialCross (normal z) u)
  have hp := R.axial_skew _ hx _ hy _ hz
  simp only [tangent,cross_twice (normal_length hz),along_sub,along_smul,
    LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul] at hr
  unfold axis at hp
  rw [turn_formula (normal_length hz),along_sub,along_add,along_smul]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,smul_eq_mul]
  rw [hp] at hr
  linarith

theorem simultaneous (ha : a ≠ 0) (hz : z ≠ 0)
    (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d) :
    R.G z (rotation A m a x) (rotation A m z (rotation A m a y)) =
      R.G z x (rotation A m z y) := by
  let B : Form E := (R.G z).compl₁₂ LinearMap.id (rotation A m z)
  have ht (b : E) (hb : b ∈ isotype A m d) (c : E) (hc : c ∈ isotype A m d) :
      B (axis A a b) c = -B b (axis A a c) := by
    change R.G z (along A (normal a) b) (rotation A m z c) =
      -R.G z b (rotation A m z (along A (normal a) c))
    rw [R.intertwine hc hz,R.original_skew hb (R.law.closed _ hz _ hc) hz]
  exact rotor_invariant (along_mem (fun i _ h => isotype_axis R.orbit.law i h) _)
    ht hx hy R.orbit.spin (R.orbit.square ha hy)

theorem exchange_remove (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d) (z : Space) :
    remove R.G (rotation A m) m d (-z) x y = remove R.G (rotation A m) m d z y x := by
  by_cases hz : z = 0
  · simp [remove,hz]
  have he := R.simultaneous hz hz hy hx
  rw [R.orbit.square hz hx,map_smul,smul_eq_mul] at he
  rw [remove_apply (neg_ne_zero.mpr hz),remove_apply hz,norm_neg,
    rotation_neg _ _ R.orbit.spin,R.exchange _ hz,map_smul,LinearMap.smul_apply,
    smul_eq_mul,he]

theorem analytic_remove (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) : AnalyticAt ℝ (fun w => remove R.G (rotation A m) m d w x y) z :=
  R.law.analytic_remove hx (R.index hy).some hz m

theorem first (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) (u : Space) : fderiv ℝ (fun w => remove R.G (rotation A m) m d w x y) z u =
      remove R.G (rotation A m) m d z (R.L u x) y :=
  R.law.first hx hy (R.index hy).some hz m u

theorem second (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : z ≠ 0) (u : Space) : fderiv ℝ (fun w => remove R.G (rotation A m) m d w x y) z u =
      -remove R.G (rotation A m) m d z x (R.L u y) :=
  R.law.second hx hy (R.index hx).some hz m u (R.stable _ _ hy)
    (fun _ ha _ hb => R.exchange_remove ha hb)

theorem reflectL (ha : Normal a) (u : Space) (hy : y ∈ isotype A m d) :
    mirrorMap (rotation A m) J a (R.L u y) =
      -R.L (turn a u) (mirrorMap (rotation A m) J a y) := by
  have hc (v : Space) (x : E) (hx : x ∈ isotype A m d) :
      R.L v (axis A a x) = axis A a (R.L v x) := by
    simp only [axis,along,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      R.commute _ _ _ hx]
  simp only [mirrorMap,LinearMap.comp_apply,R.mirror _ ha _ _ hy,map_neg]
  exact congrArg Neg.neg (rotor_push
    (along_mem (fun i _ h => isotype_axis R.orbit.law i h) (normal a))
    (hc (turn a u)) R.orbit.spin (R.orbit.actualType _ ha _ hy)).symm

end Raw
end Ward

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
