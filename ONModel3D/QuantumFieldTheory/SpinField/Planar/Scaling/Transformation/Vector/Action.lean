module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Lift a scalar test transformation to both components. Only its action
on compactly supported tests in the prescribed region is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector

open Critical FirstZero MeasureTheory QFTInfra.Foundation

variable {μ : FieldLaw 2} {n : ℕ}

theorem support_eq (f : SpinTest 2) :
    tsupport ⇑f = ⋃ j : Fin 2, tsupport ⇑(projectTest (N := 2) j f) := by
  refine Set.Subset.antisymm ?_
    (Set.iUnion_subset fun j => tsupport_projectTest_subset (N := 2) j f)
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  apply PiLp.ext
  intro j
  exact not_not.mp fun hj => h (Set.mem_iUnion.mpr ⟨j, subset_tsupport _ hj⟩)

/-- Apply the same scalar map to both coordinates of a vector test. -/
def lift (T : RealTest →ₗ[ℝ] RealTest) : SpinTest 2 →ₗ[ℝ] SpinTest 2 where
  toFun f := ∑ i, componentTest i (T (projectTest i f))
  map_add' := by
    intro f g
    simp only [componentTest, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    simp only [componentTest, map_smul, RingHom.id_apply, Finset.smul_sum]

theorem project_lift (T : RealTest →ₗ[ℝ] RealTest) (f : SpinTest 2) (j : Fin 2) :
    projectTest (N := 2) j (lift T f) = T (projectTest (N := 2) j f) := by
  change Fin (2 : ℕ+) at j
  change projectTest (N := 2) j (∑ i, componentTest i (T (projectTest i f))) = _
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [project_component, ite_eq_left rfl]
  · intro i _ hi
    rw [project_component, ite_eq_right hi.symm]

theorem lift_support (T : RealTest →ₗ[ℝ] RealTest) (f : SpinTest 2) :
    tsupport ⇑(lift T f) = ⋃ j : Fin 2, tsupport ⇑(T (projectTest (N := 2) j f)) := by
  simp only [support_eq (lift T f), project_lift]

/-- Scalar mixed moments on a region determine all finite-dimensional
laws of the corresponding vector tests, even with repeated or overlapping supports. -/
theorem map_eq (hm : RegularLaw μ) (D : Set (Point 2)) (T : RealTest →ₗ[ℝ] RealTest)
    (ht : ∀ u : RealTest, HasCompactSupport ⇑u → tsupport ⇑u ⊆ D → HasCompactSupport ⇑(T u))
    (he : ∀ {k : ℕ} (l : Fin k → Fin 2) (u : Fin k → RealTest),
      (∀ i, HasCompactSupport ⇑(u i) ∧ tsupport ⇑(u i) ⊆ D) →
        Ball.RealWord μ l u = Ball.RealWord μ l (T ∘ u))
    (f : Fin n → SpinTest 2) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hs : ∀ i, tsupport ⇑(f i) ⊆ D) :
    μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (lift T (f i))) := by
  refine map_eq_of_power_eq hm f (fun i => lift T (f i)) hf ?_ ?_
  · intro i
    change IsCompact (tsupport ⇑(lift T (f i)))
    rw [lift_support]
    exact isCompact_iUnion fun j =>
      (ht _ (hasCompactSupport_projectTest (hf i) j)
        ((tsupport_projectTest_subset (N := 2) j _).trans (hs i))).isCompact
  · intro a k
    rw [show (∑ i, a i • lift T (f i)) = lift T (∑ i, a i • f i) by
      simp only [map_sum, map_smul]]
    refine power_eq hm _ _ k fun l => ?_
    simp only [project_lift]
    have hu := sum_supported hf hs a Finset.univ
    exact he l (fun i => projectTest (N := 2) (l i) (∑ j, a j • f j))
      fun i => ⟨hasCompactSupport_projectTest hu.1 _, (tsupport_projectTest_subset _ _).trans hu.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector
end
