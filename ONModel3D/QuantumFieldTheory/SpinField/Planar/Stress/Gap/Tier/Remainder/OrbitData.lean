module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Signs

/-! # Actual mirrors and the polynomial flux rotations

Only the actual reflections of the primary space are input. The
flux half turns are computed from the three infinitesimal generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Ward

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Closure under infinitesimal rotations at finite degree and the
geometric action of the actual lattice mirrors. -/
structure OrbitData (A : Action E) (U : Submodule ℝ E) (J : Space → Module.End ℝ E)
    (m : ℕ) (d : ℝ) : Prop where
  law : A.Law
  radial : ∃ B, A.Radial B
  spin : m ≤ 4
  finite : FiniteDimensional ℝ U
  rotate : ∀ i x, x ∈ U → A.T i x ∈ U
  cover : ∀ x ∈ isotype A m d, ∃ V : Submodule ℝ E, x ∈ V ∧ V ≤ isotype A m d ∧
    FiniteDimensional ℝ V ∧ ∀ i y, y ∈ V → A.T i y ∈ V
  actual : ∀ a, ∀ x ∈ sector A U m d, J a x ∈ sector A U m d
  actualType : ∀ a, Normal a → ∀ x ∈ isotype A m d, J a x ∈ isotype A m d
  involution : ∀ a, Normal a → ∀ x, J a (J a x) = x
  conjugate : ∀ a, Normal a → ∀ u x, J a (along A u x) = along A (turn a u) (J a x)
  perpendicular : ∀ a b, Normal a → Normal b → ⟪a,b⟫_ℝ = 0 →
    ∀ x, J a (J b x) = J b (J a x)

variable {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {m : ℕ} {d : ℝ} {a b z : Space} {x : E}

theorem rotor_push {T Y D : Module.End ℝ E} {V : Submodule ℝ E}
    (hT : ∀ y ∈ V, T y ∈ V) (hd : ∀ y ∈ V, D (T y) = Y (D y))
    (hm : m ≤ 4) (hx : x ∈ V) : D (rotor m T x) = rotor m Y (D x) := by
  have hp (n : ℕ) : (T^n) x ∈ V ∧ D ((T^n) x) = (Y^n) (D x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact ⟨hT _ ih.1, ((hd _ ih.1)).trans (congrArg Y ih.2)⟩
  have he (n : ℕ) := (hp n).2
  have ht := hd _ hx
  interval_cases m <;> simp only [rotor,one_apply_eq_self,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,he,ht]

theorem rotor_negative (T : Module.End ℝ E) (x : E) (hm : m ≤ 4) :
    rotor m (-T) x = ((-1:ℝ)^m) • rotor m T x := by
  interval_cases m <;> simp only [rotor_zero,rotor_one,rotor_two,rotor_three,rotor_four,
    LinearMap.neg_apply,map_neg] <;> module

theorem rotation_unit (A : Action E) (m : ℕ) (ha : ‖a‖ = 1) :
    rotation A m a = rotor m (along A a) := by rw [rotation,axis,normal_unit ha]

theorem rotation_axis (A : Action E) (m : ℕ) (i : Fin 3) :
    rotation A m (basis i) = rotor m (A.T i) := by rw [rotation_unit _ _ (basis_unit i),along_basis]

theorem rotation_neg (A : Action E) (x : E) (hm : m ≤ 4) (z : Space) :
    rotation A m (-z) x = ((-1:ℝ)^m) • rotation A m z x := by
  have he : along A (-normal z) = -along A (normal z) := by
    rw [← neg_one_smul ℝ (normal z),along_smul,neg_one_smul]
  rw [rotation,rotation,axis,axis,normal_neg,he,rotor_negative _ _ hm]

theorem rotation_closed (h : A.Law) (m : ℕ) (z : Space) (hx : x ∈ isotype A m d) :
    rotation A m z x ∈ isotype A m d :=
  rotor_mem (along_mem (fun i _ hy => isotype_axis h i hy) _) hx _

namespace OrbitData

variable (R : OrbitData A U J m d)
include R

theorem closed (a : Space) (x : E) (hx : x ∈ sector A U m d) :
    rotation A m a x ∈ sector A U m d :=
  ⟨rotor_mem (along_mem R.rotate _) hx.1 _,rotation_closed R.law m _ hx.2⟩

theorem square (hz : z ≠ 0) (hx : x ∈ isotype A m d) :
    rotation A m z (rotation A m z x) = ((-1:ℝ)^m) • x := by
  obtain ⟨B,hb⟩ := R.radial
  obtain ⟨V,hx,hV,hfin,hv⟩ := R.cover x hx
  exact along_square R.law hb hv (fun _ hy => (mem_isotype.mp (hV hy)).2) R.spin
    (normal_length hz) hx

theorem move (ha : Normal a) (z : Space) (x : E) :
    J a (rotation A m z x) = rotation A m (turn a z) (J a x) := by
  have he : normal (turn a z) = turn a (normal z) := by simp [normal]
  rw [rotation,rotation,axis,axis,he]
  exact rotor_push (V := ⊤) (fun _ _ => trivial)
    (fun y _ => R.conjugate _ ha _ y) R.spin (show x ∈ (⊤ : Submodule ℝ E) from trivial)

theorem fixed (ha : Normal a) (x : E) :
    rotation A m a (J a x) = J a (rotation A m a x) := by
  have he : turn a a = a := by
    rw [turn_formula ha.unit,real_inner_self_eq_norm_sq,ha.unit]
    simp
  rw [R.move ha,he]

theorem axis_turn (i j : Fin 3) (x : E) : J (basis i) (A.T j x) =
    if i = j then A.T j (J (basis i) x) else -A.T j (J (basis i) x) := by
  have he := R.conjugate _ (.coord i) (basis j) x
  rw [turn_formula (basis_unit i),basis_inner,along_sub,along_add,along_smul,along_basis,
    along_basis] at he
  split <;> rename_i hij
  · subst j
    simp at he
    exact he
  · simpa [hij] using he

theorem face_turn (x : E) : J face (A.T 2 x) = -A.T 2 (J face x) := by
  have he := R.conjugate _ .diagonal (basis 2) x
  have ho : ⟪face,basis 2⟫_ℝ = 0 := by
    norm_num [face,real_inner_smul_left,inner_add_left,basis_inner]
  rw [along_basis,turn_formula face_unit,ho,zero_smul,zero_add,zero_sub,← neg_one_smul ℝ (basis 2),
    along_smul,along_basis,neg_one_smul,LinearMap.neg_apply] at he
  exact he

end OrbitData
end Ward

namespace Ward.OrbitData

open Coordinate

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {m : ℕ} {d : ℝ} {a b z : Space} {x : E}
    (R : OrbitData A U J m d)

include R

theorem commutes (hm : m = 4) (ha : Normal a)
    (ho : ⟪a,b⟫_ℝ = 0) (x : E) :
    J a (rotation A m b x) = rotation A m b (J a x) := by
  have he : turn a b = -b := by rw [turn_formula ha.unit,ho,zero_smul,zero_add,zero_sub]
  rw [R.move ha,he,rotation_neg _ _ R.spin]
  norm_num [hm]

theorem commute_turn (hm : m = 4) (ha : Normal a) (hb : Normal b)
    (ho : ⟪a,b⟫_ℝ = 0) (hx : x ∈ sector A U m d) :
    rotation A m a (rotation A m b x) = rotation A m b (rotation A m a x) := by
  obtain ⟨B,hB⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  have : FiniteDimensional ℝ (sector A U m d) := sector_finite
  have hv (i : Fin 3) (y : E) (hy : y ∈ sector A U m d) :=
    sector_axis R.law R.rotate i hy
  have hs (y : E) (hy : y ∈ sector A U m d) := (mem_sector.mp hy).2.2
  have he (y : E) (hy : y ∈ sector A U m d) :
      rotor m (along A a) (along A b y) = (-along A b) (rotor m (along A a) y) :=
    Coordinate.perpendicular R.law hB hv hs R.spin ha.unit ho hy
  rw [rotation_unit _ _ ha.unit,rotation_unit _ _ hb.unit,
    rotor_push (along_mem hv b) he R.spin hx,rotor_negative _ _ R.spin]
  norm_num [hm]

theorem orthogonal (hm : m = 4) (ha : Normal a) (hb : Normal b)
    (ho : ⟪a,b⟫_ℝ = 0) (hx : x ∈ sector A U m d) :
    mirrorMap (rotation A m) J a (mirrorMap (rotation A m) J b x) =
      mirrorMap (rotation A m) J b (mirrorMap (rotation A m) J a x) := by
  have ho' : ⟪b,a⟫_ℝ = 0 := by rw [real_inner_comm,ho]
  simp only [mirrorMap, LinearMap.comp_apply]
  rw [R.commutes hm ha ho,R.commutes hm hb ho',R.perpendicular _ _ ha hb ho]
  exact R.commute_turn hm ha hb ho (R.actual b _ (R.actual a _ hx))

theorem central (hm : m = 4) (hx : x ∈ sector A U m d) :
    rotation A m (basis 0) (rotation A m (basis 1) (rotation A m (basis 2) x)) = x := by
  subst m
  obtain ⟨B,hB⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  have : FiniteDimensional ℝ (sector A U 4 d) := sector_finite
  have h := table R.law hB (V := sector A U 4 d)
    (fun i _ hy => sector_axis R.law R.rotate i hy) (fun _ hy => (mem_sector.mp hy).2.2)
  simp only [rotation_axis]
  exact h.central hx

theorem change_axis (hm : m = 4) :
    ∃ D : E ≃ₗ[ℝ] E, ∀ x ∈ sector A U m d, D x ∈ sector A U m d ∧
      D (rotation A m face x) = rotation A m (basis 2) (D x) ∧
      D ((A.T 0 + A.T 1) x) = Real.sqrt 2 • A.T 2 (D x) := by
  subst m
  obtain ⟨B,hB⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  have : FiniteDimensional ℝ (sector A U 4 d) := sector_finite
  rw [rotation_unit _ 4 face_unit, rotation_axis]
  exact face_carry R.law hB.toPositive (fun i _ hy => sector_axis R.law R.rotate i hy)

theorem vector (hm : m = 2) : Nonempty (VectorFrame
    (fun a => (J a).restrict (R.actual a))
    (fun a => (rotation A m a).restrict (R.closed a))) := by
  subst m
  obtain ⟨B,hB⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  refine ⟨Coordinate.frame R.law hB R.rotate J (rotation A 2) R.actual R.closed ?_ ?_
    R.axis_turn R.face_turn⟩
  · intro i y _
    rw [rotation_axis,rotor_two]
  intro y _
  rw [rotation_unit _ _ face_unit,face_vector]

def turns : Rotations A U J m d where
  S := rotation A m
  law := R.law
  radial := R.radial
  finite := R.finite
  rotate := R.rotate
  actual := R.actual
  flux := R.closed
  fluxType := fun _ _ hx => rotation_closed R.law m _ hx
  actualType := R.actualType
  ray _ ha _ ht _ _ := by
    rw [rotation,rotation,axis,axis,normal_scale ha.unit ht,normal_unit ha.unit]
  reverse a _ y _ := rotation_neg A y R.spin a
  square _ hz _ hx := R.square hz hx
  involution a ha x _ := R.involution a ha x
  fixAxis _ ha x _ := R.fixed ha x
  conjugate _ ha _ _ _ _ := by rw [rotation_neg A _ R.spin, R.move ha]
  axis_turn := R.axis_turn
  face_turn := R.face_turn
  scalar hm _ _ _ _ := by subst m; exact rotor_zero _ _
  spinor hm _ _ := by
    subst m
    rw [rotation_unit _ _ face_unit,rotation_axis,rotation_axis,face_spinor]
  vector := R.vector
  spinTwo hm _ _ _ := by subst m; rw [rotation_axis,rotor_half]
  transport := R.change_axis
  orthogonal hm _ _ ha hb ho _ hx := R.orthogonal hm ha hb ho hx
  central hm _ hx := R.central hm hx

end Ward.OrbitData

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
