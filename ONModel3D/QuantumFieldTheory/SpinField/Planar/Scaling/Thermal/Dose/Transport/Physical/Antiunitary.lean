module

public import UniqueCFT.Conformal.Modular.Inclusion.Path
import UniqueCFT.Analysis.Modular.Intertwine
import UniqueCFT.Analysis.Modular.Invariant

/-! An antiunitary symmetry of the vacuum carries the modular group of an
algebra to the reversed modular group of its image, and the modular
conjugation to the modular conjugation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Entropy.PulseWord.Algebra
open Complex ClosedSubmodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {S T : StandardSubspace E} (J : Conjugation E)

private theorem cyclic_push (h : UniqueCFT.Modular.Cyclic M Ω) (hj : J.act Ω = Ω)
    (hc : ∀ X ∈ M, J.push X ∈ N) : UniqueCFT.Modular.Cyclic N Ω := by
  intro x
  obtain ⟨y, rfl⟩ := J.act.surjective x
  refine (isClosed_closure.preimage J.act.continuous).closure_subset_iff.mpr ?_ (h y)
  rintro _ ⟨X, rfl⟩
  exact subset_closure ⟨⟨_, hc X.val X.property⟩, by
    change J.push X.val Ω = J.act (X.val Ω)
    rw [J.push_apply, hj]⟩

theorem standard_image (h : StandardAt M Ω) (hj : J.act Ω = Ω) : StandardAt (J.image M) Ω := by
  refine ⟨cyclic_push J h.1 hj fun _ hX => J.push_mem_image hX, cyclic_push J h.2 hj ?_⟩
  intro X hX
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hX _ (J.mem_image.mp hY)
  simpa only [J.push_twice] using J.push_commute he

private theorem space_map (hj : J.act Ω = Ω) (M : VonNeumannAlgebra E) {x : E}
    (hx : x ∈ localSpace M Ω) : J.act x ∈ localSpace (J.image M) Ω := by
  refine closure_minimal (s := (realOrbit M Ω : Set E))
    (t := J.act ⁻¹' (localSpace (J.image M) Ω : Set E)) ?_
    ((localSpace (J.image M) Ω).isClosed.preimage J.act.continuous) hx
  rintro _ ⟨A, hA, ha, rfl⟩
  have hs : IsSelfAdjoint (J.push A) := by rw [isSelfAdjoint_iff, ← J.push_star, ha.star_eq]
  have he := selfAdjoint_mem (J.push_mem_image hA) hs Ω
  rwa [J.push_apply, hj] at he

theorem space_iff (hj : J.act Ω = Ω) (M : VonNeumannAlgebra E) (x : E) :
    x ∈ localSpace M Ω ↔ J.act x ∈ localSpace (J.image M) Ω := by
  refine ⟨space_map J hj M, fun hx => ?_⟩
  have he := space_map J hj (J.image M) hx
  rwa [J.twice, J.image_twice] at he

omit [CompleteSpace E] in
private theorem real_smul (r : ℝ) (x : E) : J.act (r • x) = r • J.act x := by
  change J.act ((r : ℂ) • x) = (r : ℂ) • J.act x
  rw [map_smulₛₗ, conj_ofReal]

/-- The conjugation as a real operator. -/
private noncomputable def real : E →L[ℝ] E where
  toFun := J.act
  map_add' := map_add _
  map_smul' := real_smul J
  cont := J.act.continuous

private theorem proj_map {K L : ClosedSubmodule ℝ E} (h : ∀ x, x ∈ K ↔ J.act x ∈ L) (x : E) :
    J.act (proj K x) = proj L (J.act x) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((h _).mp (proj_mem K x)) ?_).symm
  intro w hw
  have hm : J.act w ∈ K := (h _).mpr (by rwa [J.twice])
  have hi := Submodule.starProjection_inner_eq_zero (K := K.toSubmodule) x _ hm
  rw [real_inner_eq_re_inner ℂ] at hi ⊢
  rw [← map_sub, ← J.twice w, J.inner_eq, inner_re_symm]
  exact hi

variable (h : ∀ x, x ∈ S.toClosedSubmodule ↔ J.act x ∈ T.toClosedSubmodule)
include h

omit [CompleteSpace E] in
private theorem mulI_map (x : E) :
    x ∈ S.toClosedSubmodule.mulI ↔ J.act x ∈ T.toClosedSubmodule.mulI := by
  constructor <;> intro hx <;> obtain ⟨y, hy, he⟩ := mem_mulI_iff.mp hx
  · refine mem_mulI_iff.mpr ⟨-J.act y, T.toClosedSubmodule.toSubmodule.neg_mem ((h y).mp hy), ?_⟩
    rw [he, map_smulₛₗ, conj_I, neg_smul, smul_neg]
  · refine mem_mulI_iff.mpr ⟨-J.act y, S.toClosedSubmodule.toSubmodule.neg_mem ((h _).mpr (by rwa [J.twice])), ?_⟩
    rw [← J.twice x, he, map_smulₛₗ, conj_I, neg_smul, smul_neg]

private theorem transform_map (x : E) :
    J.act (transform S x) = transform T (J.act x) := by
  rw [transform_apply, transform_apply, real_smul, map_add, proj_map J h,
    proj_map J (mulI_map J h)]

private theorem flip_map (x : E) : J.act (flip S x) = flip T (J.act x) := by
  change J.act ((1/2 : ℝ) • (proj _ x - proj _ x)) = (1/2 : ℝ) • (proj _ _ - proj _ _)
  rw [real_smul, map_sub, proj_map J h, proj_map J (mulI_map J h)]

/-- The modular group runs backwards on the image. -/
theorem motion_image (t : ℝ) (x : E) : J.act (motion S t x) = motion T (-t) (J.act x) := by
  rw [← motion_complement]
  refine intertwine_motion (B := real J) (S := S) (T := T.symplComp) (fun n y => ?_) t x
  change J.act (I • generator S n y) = I • generator T.symplComp n (J.act y)
  rw [generator_complement, map_smulₛₗ, conj_I, neg_smul, neg_apply, smul_neg]
  exact congrArg (fun z => -(I • z)) (intertwine_cfc (B := real J) (transform_map J h)
    (frequency_continuous n) y)

/-- The polar conjugations correspond. -/
theorem polar_image (x : E) : J.act (polar S x) = polar T (J.act x) := by
  have hc : Continuous fun y : E => polar S y := (polar S).continuous
  have hd : Continuous fun y : E => polar T y := (polar T).continuous
  refine (modulus_dense S).induction_on (p := fun y => J.act (polar S y) = polar T (J.act y)) x
    (isClosed_eq (J.act.continuous.comp hc) (hd.comp J.act.continuous)) fun y => ?_
  have hm : J.act (modulus S y) = modulus T (J.act y) :=
    intertwine_cfc (B := real J) (transform_map J h) (by fun_prop) y
  rw [polar_modulus, hm, polar_modulus, flip_map J h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
