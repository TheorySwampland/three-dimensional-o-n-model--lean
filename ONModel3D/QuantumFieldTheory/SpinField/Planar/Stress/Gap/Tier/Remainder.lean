module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Fifth

/-! # Restriction to the finite sector and the residual primary target -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {m : ℕ} {d : ℝ} {a b z : Space} {x y : E}
    (R : Residual A U J H m d)

/-- The compensated primary data on exactly the frozen degree sector. -/
def primary (hH : ∀ t, 0 < t → Grading.Positive (H t)) :
    Primary m (3-d) (sector A U m d) where
  J a := (J a).restrict (R.actual a)
  S a := (R.S a).restrict (R.flux a)
  F z := (R.F z).compl₁₂ (sector A U m d).subtype (sector A U m d).subtype
  growth x y := R.F_growth x.property y.property
  exchange z x y := R.F_exchange x.property.2 y.property.2 z
  square _ ha x := Subtype.ext (R.C_squared ha x.property.2)
  mirror _ ha z x y := R.F_mirror ha x.property.2 y.property.2 z
  gram _ ha x := (R.positive ha).gram x.property.2
  definite i x hx := R.K_definite hH x.property (Subtype.coe_ne_coe.mpr hx) i
  scalarAction hm _ ha x := Subtype.ext (R.scalar hm _ ha _ x.property)
  spinorAction hm x := Subtype.ext (R.spinor hm _ x.property)
  vectorAction := R.vector

variable {c : Part}

include R in
theorem target (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hu : x ∈ U) (hp : A.Primary d x) (hs : A.Spin m x) (ha : Aligned J c x) :
    Target c m (3-d) :=
  ⟨sector A U m d,_,_,R.primary hH,⟨x,hu,hp,hs⟩,
    Aligned.restrict (y := (⟨x,hu,hp,hs⟩ : sector A U m d)) ha R.actual⟩

end Residual

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {L : Module.End ℝ E} {x : E}
    (R : Residual A U J H 4 3)

include R in
theorem translation (h : A.Heat H L) (hu : x ∈ U) (hp : A.Primary 3 x) (hs : A.Spin 4 x) :
    L x = 0 := by
  let p := R.primary h.positive
  let X : sector A U 4 3 := ⟨x,hu,hp,hs⟩
  have hd (Y : sector A U 4 3) : Regular (3-3) (p.entry (basis 2) Y) := by
    change Regular (3-3) (fun z => R.F z (Y:E) (R.C (basis 2) Y))
    rw [sub_self]
    exact R.regular rfl rfl _ Y.property _ (R.C_sector (basis 2) Y.property)
  refine p.translation_zero (by norm_num) (by norm_num) 2 hd X h hp fun r hr => ?_
  change R.K (basis 2) (r • basis 2) x x = _
  rw [R.K_coord 2 hr (show x ∈ sector A U 4 3 from X.property), R.last]

variable {c : Part} {a : Space}

theorem commute_equal (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (i : Fin 3) (ha : Normal a)
    (ho : ⟪basis i,a⟫_ℝ = 0) : R.C (basis i) x = R.C a x := by
  let p := R.primary hH
  have he : p.C (basis i) = p.C a := p.equal_of_commute (by norm_num) (by norm_num)
    i ha (fun y => Subtype.ext (R.orthogonal rfl _ _ (.coord i) ha ho _ y.property))
  exact congrArg Subtype.val (DFunLike.congr_fun he (⟨x,hx⟩ : sector A U 4 3))

theorem same (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (ha : Normal a) : R.C (basis 2) x = R.C a x := by
  cases ha with
  | coord i =>
    by_cases hi : 2 = i
    · rw [hi]
    exact R.commute_equal hH hx 2 (.coord i) (by simp [basis_inner,hi])
  | diagonal =>
    exact R.commute_equal hH hx 2 .diagonal (by
      norm_num [face,real_inner_smul_right,inner_add_right,basis_inner])

theorem square_four (ha : Normal a) (hx : x ∈ isotype A 4 3) : R.S a (R.S a x) = x := by
  have hne : a ≠ 0 := norm_ne_zero_iff.mp (ha.unit.trans_ne one_ne_zero)
  rw [R.square _ hne _ hx]
  norm_num

theorem aligned_fixed (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U 4 3) (ha : Aligned J c x) : R.C (basis 2) x = x := by
  have h₂ : R.S (basis 2) x = R.C (basis 2) x := by rw [R.C_apply,ha.third]
  have h₁ : R.S (basis 1) (R.C (basis 2) x) = J (basis 0) x := by
    rw [R.same hH hx (.coord 1), R.C_apply,
      R.square_four (.coord 1) (R.actualType _ (.coord 1) _ hx.2), ha.second, ha.first]
  have h₀ := R.central rfl x hx
  rw [h₂,h₁] at h₀
  exact (R.same hH hx (.coord 0)).trans h₀

theorem mirror (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hu : x ∈ U) (hp : A.Primary 3 x) (hs : A.Spin 4 x) (ha : Aligned J c x)
    (hno : Normal a) : J a x = R.S a x := by
  have hx : x ∈ sector A U 4 3 := ⟨hu,hp,hs⟩
  have he := (R.same hH hx hno).symm.trans (R.aligned_fixed hH hx ha)
  have h := congrArg (R.S a) he
  rw [R.C_apply,R.square_four hno (R.actualType _ hno _ hx.2)] at h
  exact h

theorem axis_turn_eq {i : Fin 3} (hx : x ∈ sector A U 4 3) (he : R.S (basis i) x = -x) :
    A.T i (A.T i x) = -x := by
  obtain ⟨B,hb⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  exact half_negative (Coordinate.fifth R.law hb R.rotate hx.1 (mem_sector.mp hx).2.2 i)
    ((R.spinTwo rfl i _ hx).symm.trans he)

include R in
theorem axis_negative (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hu : x ∈ U) (hp : A.Primary 3 x) (hs : A.Spin 4 x) (ha : Aligned J c x)
    (i : Fin 3) (hJ : J (basis i) x = -x) : A.T i (A.T i x) = -x :=
  R.axis_turn_eq (i := i) ⟨hu,hp,hs⟩ ((R.mirror hH hu hp hs ha (.coord i)).symm.trans hJ)

include R in
theorem axis_positive (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hu : x ∈ U) (hp : A.Primary 3 x) (hs : A.Spin 4 x) (ha : Aligned J c x)
    (i : Fin 3) (hJ : J (basis i) x = x) :
    A.T i (A.T i (A.T i x)) = (-4:ℝ) • A.T i x := by
  obtain ⟨B,hb⟩ := R.radial
  have : FiniteDimensional ℝ U := R.finite
  have he := (R.mirror hH hu hp hs ha (.coord i)).symm.trans hJ
  rw [R.spinTwo rfl i _ ⟨hu,hp,hs⟩] at he
  exact half_positive (Coordinate.fifth R.law hb R.rotate hu hs i) he

include R in
theorem face_negative (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hu : x ∈ U) (hp : A.Primary 3 x) (hs : A.Spin 4 x) (ha : Aligned J c x)
    (hJ : J face x = -x) : (A.T 0 + A.T 1) ((A.T 0 + A.T 1) x) = (-2:ℝ) • x := by
  have hx : x ∈ sector A U 4 3 := ⟨hu,hp,hs⟩
  obtain ⟨D,hD⟩ := R.transport rfl
  have he := (R.mirror hH hu hp hs ha .diagonal).symm.trans hJ
  obtain ⟨hy,hS,hT⟩ := hD x hx
  rw [he,map_neg] at hS
  have hz := R.axis_turn_eq (i := 2) hy hS.symm
  have hb (i) : A.T i x ∈ sector A U 4 3 :=
    ⟨R.rotate i x hu,isotype_axis R.law i hx.2⟩
  have hsum : (A.T 0 + A.T 1) x ∈ sector A U 4 3 :=
    (sector A U 4 3).add_mem (hb 0) (hb 1)
  apply D.injective
  rw [(hD _ hsum).2.2,hT,map_smul,map_smul,hz,smul_smul,
    ← sq, Real.sq_sqrt (by norm_num),smul_neg,neg_smul]

end Residual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
