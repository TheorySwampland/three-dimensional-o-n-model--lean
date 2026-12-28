module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Chart

/-! # Identification of the physical mirrors on Euclidean space -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

variable {P : System ν z n E} {x y : E} {v w : Point 2}

open Grading

open Tier (Space basis face turn Normal turn_formula)
open scoped InnerProductSpace

def point : Space ≃L[ℝ] Point 2 := PiLp.continuousLinearEquiv 2 ℝ _

@[simp] theorem point_apply (w : Space) (i : Fin 3) : point w i = w i := rfl

@[simp] theorem point_axis (i : Fin 3) : point (basis i) = axis i := by
  funext j
  simp [basis, axis, PiLp.single_apply, Pi.single_apply]

theorem basis_injective : Function.Injective basis := by
  intro i j he
  by_contra h
  have hw := Tier.basis_inner i j
  rw [ite_eq_right h, he, Tier.basis_inner, ite_eq_left rfl] at hw
  exact one_ne_zero hw

theorem face_ne (i : Fin 3) : face ≠ basis i := by
  intro h
  have h₀ := congrArg (fun v : Space => v 0) h
  fin_cases i <;> norm_num [face, basis, PiLp.single_apply] at h₀

open scoped Classical in
def planeMotion (a : Space) : Motion :=
  if h : ∃ i, a = basis i then Motion.coord h.choose else Motion.face

@[simp] theorem planeMotion_basis (i : Fin 3) : planeMotion (basis i) = Motion.coord i := by
  have h : ∃ j, basis i = basis j := ⟨i, rfl⟩
  rw [planeMotion, dite_eq_left h, ← basis_injective h.choose_spec]

@[simp] theorem planeMotion_face : planeMotion face = Motion.face := by
  rw [planeMotion, dite_eq_right (not_exists.mpr face_ne)]

theorem Motion.apply_loc (g : Motion) (x : Point 2) (i : Fin 3) :
    g.loc x i = (direction (g.2 i) : ℝ) * x (g.1 i) := rfl

theorem planeMotion_axis (i : Fin 3) (w : Space) :
    (Motion.coord i).loc (point w) = point (-(turn (basis i) w)) := by
  rw [turn_formula (Tier.basis_unit i)]
  funext j
  by_cases hj : j = i
  · subst j
    simp [Motion.apply_loc, Motion.coord, direction, basis, EuclideanSpace.inner_single_left]
  · simp [Motion.apply_loc, Motion.coord, direction, basis, hj]

theorem planeMotion_diagonal (w : Space) :
    Motion.face.loc (point w) = point (-(turn face w)) := by
  rw [turn_formula Tier.face_unit]
  have h : ⟪face, w⟫_ℝ = (Real.sqrt 2)⁻¹ * (w 0 + w 1) := by
    simp [face, basis, real_inner_smul_left, inner_add_left, EuclideanSpace.inner_single_left, mul_add]
  rw [h]
  funext j
  fin_cases j <;>
    norm_num [Motion.apply_loc, Motion.face, direction, Equiv.swap_apply_def, face, basis,
      PiLp.single_apply] <;>
    field_simp <;> ring_nf <;> norm_num <;> ring

theorem planeMotion_loc {a : Space} (ha : Normal a) (w : Space) :
    (planeMotion a).loc (point w) = point (-(turn a w)) := by
  cases ha with
  | coord i => rw [planeMotion_basis, planeMotion_axis]
  | diagonal => rw [planeMotion_face, planeMotion_diagonal]

theorem position_inj (a₀ : Spacing) : Function.Injective (position a₀) := by
  intro x y h
  funext i
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀ a₀.property.ne' (congrFun h i))

theorem planeMotion_involution {a : Space} (ha : Normal a) :
    (planeMotion a).index ∘ (planeMotion a).index = id := by
  funext x
  apply position_inj (mesh 1)
  rw [Function.comp_apply, id_eq, Motion.location, Motion.location]
  obtain ⟨w, hw⟩ := point.surjective (position (mesh 1) x)
  rw [← hw, planeMotion_loc ha, planeMotion_loc ha]
  simp [turn]

theorem planeMotion_orthogonal {a b : Space} (ha : Normal a) (hb : Normal b)
    (h : ⟪a,b⟫_ℝ = 0) :
    (planeMotion a).index ∘ (planeMotion b).index =
      (planeMotion b).index ∘ (planeMotion a).index := by
  funext x
  apply position_inj (mesh 1)
  rw [Function.comp_apply, Function.comp_apply, Motion.location, Motion.location,
    Motion.location, Motion.location]
  obtain ⟨w, hw⟩ := point.surjective (position (mesh 1) x)
  rw [← hw, planeMotion_loc hb, planeMotion_loc ha, planeMotion_loc ha, planeMotion_loc hb]
  have h' : ⟪b,a⟫_ℝ = 0 := (real_inner_comm _ _).trans h
  simp only [turn_formula ha.unit, turn_formula hb.unit, inner_neg_right, inner_sub_right,
    inner_add_right, real_inner_smul_right, h, h', mul_zero, zero_add, zero_sub, neg_neg]
  congr 1
  abel

namespace Symmetry

variable (A : Symmetry P)

theorem rotate_eq {g k : Motion} (h : g.index = k.index) (x : P.carrier) :
    A.rotate g x = A.rotate k x := by
  change P.project (A.act g x) = P.project (A.act k x)
  apply project_of_eq
  rw [A.value, A.value]
  funext j σ
  rw [Motion.act_apply, Motion.act_apply, h]

def J (a : Space) : Module.End ℝ P.carrier := A.rotate (planeMotion a)

theorem stable (a : Space) (x : P.carrier) (hx : x ∈ P.quotient.space p) :
    A.J a x ∈ P.quotient.space p :=
  A.rotate_stable _ _ hx

theorem involution (a : Space) (ha : Normal a) (x : P.carrier) : A.J a (A.J a x) = x := by
  rw [J, rotate_product]
  refine (A.rotate_eq ?_ x).trans (A.rotate_identity x)
  exact (Motion.compose ..).trans ((planeMotion_involution ha).trans Motion.one.symm)

theorem perpendicular (a b : Space) (ha : Normal a) (hb : Normal b) (h : ⟪a,b⟫_ℝ = 0)
    (x : P.carrier) : A.J a (A.J b x) = A.J b (A.J a x) := by
  rw [J, J, rotate_product, rotate_product]
  exact A.rotate_eq ((Motion.compose ..).trans
    ((planeMotion_orthogonal ha hb h).trans (Motion.compose ..).symm)) x

end Symmetry

section

/-! ## The diagonal plane -/

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Tier (face basis)

def diagonalPlane : Normal := Normal.diag 0 1 (by decide) 1 (.inl rfl)

theorem diagonal_plane_pair (hν : IsFreeBoundaryState betaChi ν)
    (hX : IsBoundedObservable X) (hx : DependsOn X (box t : Set Site)) (hs : 2*t ≤ s) :
    0 ≤ mixed ν X (fun σ => X (σ ∘ Motion.face.index)) 0 ((s:ℤ) • diagonalPlane.v) := by
  have hm := (Threshold.reflected hν).1
  have hp := diagonalPlane.mirror_preserving hm s
  have ha : diagonalPlane.mirror s '' (box t : Set Site) ⊆
      {x | (s:ℤ) ≤ diagonalPlane.ht x} := by
    rintro _ ⟨x, hx', rfl⟩
    change (s:ℤ) ≤ diagonalPlane.ht (diagonalPlane.mirror s x)
    rw [Normal.ht_mirror, diagonalPlane, Normal.diag_ht, one_mul]
    have h₀ := (Displacement.coord_le (show x ∈ box t from hx') 0).2
    have h₁ := (Displacement.coord_le (show x ∈ box t from hx') 1).2
    omega
  have hl := Displacement.inBox_bounded ν hX hx
  have h := diagonalPlane.mirror_positive hm _ _ ((box t).finite_toSet.image _)
    ha _ (hl.pullback hp)
  refine h.trans_eq (integral_congr_ae (ae_of_all _ fun σ => ?_))
  have hi : (σ ∘ diagonalPlane.mirror s) ∘ diagonalPlane.mirror s = σ :=
    funext fun x => congrArg σ (diagonalPlane.mirror_involutive s x)
  have he : QFTInfra.LatticeMaximalCorrelation.translate ((s:ℤ) • diagonalPlane.v) σ ∘
      Motion.face.index = σ ∘ diagonalPlane.mirror s := by
    have hh : Motion.face.index = diagonalPlane.mirror 0 := by
      rw [Motion.face_index, diagonalPlane, Normal.diag_mirror]
      rfl
    funext z
    rw [hh]
    change σ ((s:ℤ) • diagonalPlane.v + diagonalPlane.mirror 0 z) = σ (diagonalPlane.mirror s z)
    rw [Normal.mirror_zero, Normal.mirror_eq]
  have hz : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  change X (σ ∘ diagonalPlane.mirror s) * X ((σ ∘ diagonalPlane.mirror s) ∘ diagonalPlane.mirror s) =
    X (QFTInfra.LatticeMaximalCorrelation.translate 0 σ) *
      X (QFTInfra.LatticeMaximalCorrelation.translate ((s:ℤ) • diagonalPlane.v) σ ∘ Motion.face.index)
  rw [hi, he, hz, mul_comm]

theorem diagonal_location (a : Spacing) (s : ℕ) :
    position a ((s:ℤ) • diagonalPlane.v) = (a.val * s) • (axis 0 + axis 1 : Point 2) := by
  funext i
  fin_cases i <;> norm_num [position, diagonalPlane, Normal.diag_v, axis, Pi.single_apply]

namespace Readings

variable (R : Readings P) (A : Symmetry P)

theorem face_nonneg (x : E) :
    0 ≤ R.pair (point face) x (A.act Motion.face x) := by
  have hu : 0 < (Real.sqrt 2)⁻¹ := by positivity
  let k := fun j => ⌊(Real.sqrt 2)⁻¹ * n j⌋₊
  have he : Tendsto (fun j => position (mesh (n j)) ((k j:ℤ) • diagonalPlane.v))
      atTop (𝓝 (point face)) := by
    simp only [diagonal_location, face, map_smul, map_add, point_axis]
    exact (PointSource.fraction_limit R.growing hu).smul tendsto_const_nhds
  have hv : point face ≠ 0 := (map_ne_zero_iff point point.injective).mpr
    (norm_ne_zero_iff.mp (Tier.face_unit.trans_ne one_ne_zero))
  refine ge_of_tendsto (R.origin x (A.act Motion.face x) hv he) ?_
  filter_upwards [(P.source x).support_fraction (half_pos hu)] with j hj
  have hr : 2 * (P.source x).r j ≤ k j := by
    refine (Nat.mul_le_mul_left 2 hj).trans (Nat.le_floor ?_)
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  rw [A.value]
  exact diagonal_plane_pair P.free ((P.source x).bounded j) ((P.source x).support j) hr

theorem core_face_nonneg (x : P.carrier) :
    0 ≤ R.core (point face) x (A.J face x) := by
  rw [Symmetry.J, planeMotion_face]
  exact (R.face_nonneg A x).trans_eq (R.pair_project_right _ _ _).symm

end Readings

end

/-! ## Oriented axes and the ordinary two-point kernel -/


theorem Motion.swap_axis (i : Fin 3) : (Motion.swap i).loc (axis i) = axis 2 := by
  funext k
  fin_cases i <;> fin_cases k <;>
    norm_num [Motion.swap, Motion.apply_loc, direction, axis, Pi.single_apply, Equiv.swap_apply_def]

theorem Motion.swap_coord (i : Fin 3) :
    (Motion.swap i).index ∘ (Motion.coord i).index =
      (Motion.coord 2).index ∘ (Motion.swap i).index := by
  rw [Motion.coord_index, Motion.coord_index]
  funext x k
  fin_cases i <;> fin_cases k <;>
    norm_num [Motion.swap, Motion.index, direction, axisReflection, signedPermutation,
      Equiv.swap_apply_def]
  · change Function.update x 2 (-x 2) 0 = x 0
    simp
  · change Function.update x 2 (-x 2) 1 = x 1
    simp
  · change Function.update x 2 (-x 2) 2 = -x 2
    simp

namespace Symmetry

variable (A : Symmetry P)

def orient (i : Fin 3) : P.carrier ≃ₗ[ℝ] P.carrier := A.equiv (Motion.swap i)

theorem orient_last (x : P.carrier) : A.orient 2 x = x := by
  refine (A.rotate_eq (g := Motion.swap 2) ?_ x).trans (A.rotate_identity x)
  simp [Motion.swap, Motion.identity]

theorem orient_coord (i : Fin 3) (x : P.carrier) :
    A.orient i (A.J (basis i) x) = A.J (basis 2) (A.orient i x) := by
  change A.rotate (Motion.swap i) (A.J (basis i) x) = A.J (basis 2) (A.rotate (Motion.swap i) x)
  rw [J, J, planeMotion_basis, planeMotion_basis, A.rotate_product, A.rotate_product]
  exact A.rotate_eq ((Motion.compose ..).trans
    ((Motion.swap_coord i).trans (Motion.compose ..).symm)) x

end Symmetry

namespace Readings

variable (R : Readings P) (A : Symmetry P)

def G (z : Space) : Form P.carrier := R.core (point z)

theorem ordinary {z : Space} (hz : z ≠ 0) {i j : ℕ → Site} (x y : P.carrier)
    (hh : Tendsto (fun k => position (mesh (n k)) (j k - i k)) atTop (𝓝 (point z))) :
    Tendsto (fun k => mixed ν ((P.quotient.source x).X k) ((P.quotient.source y).X k)
      (i k) (j k)) atTop (𝓝 (R.G z x y)) :=
  R.moving x y ((map_ne_zero_iff _ point.injective).mpr hz) hh

theorem analytic (x y : P.carrier) {z : Space} (hz : z ≠ 0) :
    AnalyticAt ℝ (fun w => R.G w x y) z :=
  (R.core_analytic x y ((map_ne_zero_iff _ point.injective).mpr hz)).comp
    (f := point) (point.toContinuousLinearMap.analyticAt z)

theorem swap (z : Space) (x y : P.carrier) : R.G (-z) x y = R.G z y x := by
  rw [G, G, map_neg]
  exact R.core_exchange _ _ _

theorem reflect (a : Space) (ha : Normal a) (z : Space) (x y : P.carrier) :
    R.G (-(turn a z)) (A.J a x) (A.J a y) = R.G z x y := by
  rw [G, G, ← planeMotion_loc ha]
  exact R.core_motion A _ _ x y

theorem plane (i : Fin 3) (hu : 0 < u) (x y : P.carrier) :
    R.G (u • basis i) x (A.J (basis i) y) =
      P.quotient.plane u (A.orient i x) (A.orient i y) := by
  have hh := R.core_motion A (Motion.swap i) (u • axis i) x (A.J (basis i) y)
  rw [map_smul, Motion.swap_axis] at hh
  rw [G, map_smul, point_axis, ← hh]
  change R.core _ (A.orient i x) (A.orient i (A.J (basis i) y)) = _
  rw [A.orient_coord, Symmetry.J, planeMotion_basis]
  exact R.core_axis A hu _ _

theorem positive (a : Space) (ha : Normal a) (x : P.carrier) :
    0 ≤ R.G a x (A.J a x) := by
  cases ha with
  | coord i =>
    have h := R.plane A i one_pos x x
    rw [one_smul] at h
    rw [h]
    exact P.quotient.plane_nonneg one_pos _
  | diagonal => exact R.core_face_nonneg A x

end Readings

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
