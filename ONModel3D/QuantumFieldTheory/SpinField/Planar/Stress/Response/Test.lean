module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample

/-! A two-window experiment for constant stress normalization. The two
responses use the same tensor functional as the unprojected Ward identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {μ : FieldLaw 2} {Δ B : ℝ}

theorem tsupport_first (f : RealTest) :
    tsupport ⇑(componentTest (N := 2) 0 f) ⊆ tsupport ⇑f :=
  tsupport_comp_subset (g := fun t : ℝ => t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    (zero_smul _ _) f

theorem compact_first {f : RealTest} (h : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(componentTest (N := 2) 0 f) :=
  h.of_isClosed_subset (isClosed_tsupport _) (tsupport_first f)

namespace Test

def magnetic (u : Test) : Fin 2 → SpinTest 2 :=
  ![componentTest 0 u.left, componentTest 0 u.right]

def window (u : Test) (c : Part) (x : Point 2) : Tensor :=
  component (strain (velocity u.stream) x) c

theorem compact_magnetic (u : Test) : ∀ i, HasCompactSupport ⇑(u.magnetic i) := by
  intro i
  fin_cases i
  · exact compact_first u.compact_left
  · exact compact_first u.compact_right

theorem isWindow (u : Test) (c : Part) : IsWindow (u.window c) :=
  isWindow_component (strain_isWindow (velocity_compact u.compact_stream)) c

theorem add_window (u : Test) : u.window .diagonal + u.window .shear =
    strain (velocity u.stream) := by
  funext x
  simp [window, component]

theorem support_window (u : Test) (c : Part) :
    tsupport (u.window c) ⊆ tsupport (strain (velocity u.stream)) :=
  tsupport_comp_subset (g := fun A : Tensor => component A c) (by cases c <;> simp [component]) _

theorem apart_left (u : Test) (c : Part) {x : Point 2} (hx : x ∈ tsupport (u.window c)) :
    x ∉ tsupport ⇑u.left := fun h => strain_off (u.inner x h) (u.support_window c hx)

theorem apart_right (u : Test) (c : Part) {x : Point 2} (hx : x ∈ tsupport (u.window c)) :
    x ∉ tsupport ⇑u.right :=
  fun h => strain_off (a := 0) (u.outer x h) (u.support_window c hx)

theorem separated (u : Test) (c : Part) (x : Point 2) (hx : x ∈ tsupport (u.window c))
    (y : Config 2 2) (hy : ∀ i, y i ∈ tsupport ⇑(u.magnetic i)) :
    Function.Injective (Fin.cons x y) := by
  have h₀ := tsupport_first u.left (hy 0)
  have h₁ := tsupport_first u.right (hy 1)
  rw [Fin.cons_injective_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact u.apart_left c hx h₀
    · exact u.apart_right c hx h₁
  · have hn : y 0 ≠ y 1 := fun h =>
      (Set.disjoint_left.mp u.apart) (h ▸ h₀ : y 1 ∈ tsupport ⇑u.left) h₁
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl

end Test

/-- The two projected components act on the same compact magnetic windows. -/
def reading (T : Insertion) (u : Test) (c : Part) : ℝ :=
  T 2 u.magnetic (u.window c)

theorem reading_sum (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T) (u : Test) :
    reading T u .diagonal + reading T u .shear =
      wardResponse μ Δ (velocity u.stream) u.magnetic := by
  rw [reading, reading, ← hi.add u.compact_magnetic (u.isWindow _) (u.isWindow _), u.add_window]
  exact ward_iff_response.mp hw 2 _ u.compact_magnetic _ (velocity_compact u.compact_stream)

private theorem rigid_variation {f ψ : RealTest} {a : ℝ}
    (h : ∀ x ∈ tsupport ⇑f, ∀ i, velocity ψ i x = (Pi.single 0 a : Point 2) i) (Δ : ℝ) :
    wardTest Δ (velocity ψ) (componentTest 0 f) =
      (-a) • componentTest (N := 2) 0 (axisDerivative 0 f) := by
  apply SchwartzMap.ext
  intro x
  rw [wardTest_apply, velocity_trace]
  simp only [mul_zero, zero_smul, zero_sub, smul_apply, componentTest_apply]
  have he : ⇑(componentTest (N := 2) 0 f) =
      fun y => f y • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : SpinSpace 2) := rfl
  rw [he]
  erw [fderiv_smul_const f.differentiableAt, ContinuousLinearMap.smulRight_apply]
  let e : SpinSpace 2 := EuclideanSpace.single 0 1
  change -(fderiv ℝ f x (fun j => velocity ψ j x) • e) = -a • (fderiv ℝ f x (Pi.single 0 1) • e)
  by_cases hx : x ∈ tsupport ⇑f
  · have hv : (fun j => velocity ψ j x) = a • (Pi.single 0 1 : Point 2) := by
      rw [funext (h x hx), ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hv, map_smul, smul_eq_mul, ← smul_assoc, smul_eq_mul, neg_mul, neg_smul]
  · simp [fderiv_of_notMem_tsupport ℝ hx]

/-- Only translation of the first scalar probe contributes to the Ward response. -/
theorem reading_sum_integral (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    (u : Test) :
    reading T u .diagonal + reading T u .shear =
      -u.speed * ∫ σ : Field 2,
        σ (componentTest 0 (axisDerivative 0 u.left)) * σ (componentTest 0 u.right) ∂μ.toMeasure := by
  have hL := rigid_variation (ψ := u.stream) (f := u.left) (a := u.speed)
    (fun x hx => (u.inner x hx).self_of_nhds) Δ
  have hR := rigid_variation (ψ := u.stream) (f := u.right) (a := 0)
    (fun x hx i => by simpa only [Pi.single_zero, Pi.zero_apply] using
      (u.outer x hx).self_of_nhds i) Δ
  rw [reading_sum hi hw u, wardResponse, Fin.sum_univ_two]
  simp only [Test.magnetic, Matrix.cons_val_zero, Matrix.cons_val_one, hL, hR,
    neg_zero, zero_smul, mixedMoment, Fin.prod_univ_two, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    map_smul, smul_eq_mul, map_zero, mul_zero, integral_zero, add_zero, mul_assoc,
    integral_const_mul]

theorem reading_sum_zero (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T)
    {u : Test} (hu : u.speed = 0) : reading T u .diagonal + reading T u .shear = 0 := by
  rw [reading_sum_integral hi hw, hu, neg_zero, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
