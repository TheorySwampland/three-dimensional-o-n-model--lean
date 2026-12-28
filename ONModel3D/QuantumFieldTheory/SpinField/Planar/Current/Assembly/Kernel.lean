module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.TwoPoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Input

/-!
# The current from point splitting and the lattice limit

A conformal mixed kernel with point splitting has the normalized two-
and three-point functions. If it is also the limit of the bond
correlations, it inherits linearity, internal symmetry and the unit
charge from the lattice. Both the bond and the spin pair then measure
the same current.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open Current.Lattice (currentCoefficient IsLatticeCurrent SpinPairMeasurement)
open Lattice.Bound (IsLimit exists_limit)
open Lattice.Contact (harmonic harmonic_vanishing insertionLimit_of_twist)
open Insertion (single current_of_splitting pairLimit_of_multiple)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}

/-- A mixed kernel obtained from K by replacing each current by a spin pair. -/
structure IsSplitKernel (K : Kernel 2) (Δ B : ℝ) (G : Mixed) : Prop where
  magnetic : ∀ n l (x : Config 2 n), Function.Injective x → G n (spin ∘ l) x = K n l x
  conformal : ScalarCurrentKernel.IsConformal G (fun _ => Δ)
  splitting : Multiple.HasPointSplitting K Δ B G
  single : Multiple.HasSingleSplitting G Δ B

/-- Convergence of all correlations identifies every subsequential limit. -/
theorem limit_eq (hs : HasLatticeCorrelations ν (observable z) G) {a : ℕ → Spacing}
    (ha : Vanishing a) {H : Mixed} (hH : IsLimit ν z a H) {n : ℕ} (l : Fin n → Label)
    {x : Config 2 n} (hx : Function.Injective x) : H n l x = G n l x := by
  have hu := hs n l [] {x} isCompact_singleton (by rintro _ rfl; exact hx)
  have h₁ := (hu.tendsto_at (Set.mem_singleton x)).comp (Lattice.Contact.vanishing_atBot ha)
  exact tendsto_nhds_unique
    (hH.tendsto l hx (Lattice.Bound.tendsto_cell ha (tendsto_const_nhds (x := x)))) h₁

theorem positive_spinOne (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : B ≠ 0) (h₁ : HasSpinOne (K 4) Δ B) :
    0 < B :=
  SpinOne.positive_of_nonzero (Stress.magneticExtension_conformal hν hS h)
    (fun l x _ => congrFun (Stress.magneticExtension_spin K 4 l) x) hB h₁

/-- All properties of the kernel in the unit of its charge. -/
theorem currentKernel_of_parts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (hG : IsSplitKernel K Δ B G) (hs : HasLatticeCorrelations ν (observable z) G) :
    IsCurrentKernel K Δ (currentCoefficient B) G := by
  obtain ⟨φ, hφ, H, hH⟩ := exists_limit hν hS h ht harmonic_vanishing
  have ha : Vanishing (harmonic ∘ φ) := harmonic_vanishing.comp hφ.tendsto_atTop
  have he (n : ℕ) (l : Fin n → Label) (x : Config 2 n) (hx : Function.Injective x) :
      G n l x = H n l x := (limit_eq hs ha hH l hx).symm
  have h₄ (l : Fin 4 → Fin 2) (x : Config 2 4) (hx : Function.Injective x) := hG.magnetic 4 l x hx
  exact {
    positive := SpinOne.currentCoefficient_pos (positive_spinOne hν hS h hB h₁)
    magnetic := hG.magnetic
    conformal := hG.conformal
    linear := fun n l x hx i => by
      simp only [he n _ x hx]
      exact hH.spin_linear n l x i
    symmetry := fun n l x hx U hU => by
      rw [he n _ x hx, he n _ x hx]
      exact limit_symmetry hν hH ha l hx hU
    twoPoint := SpinOne.twoPoint_of_amplitude hG.conformal hG.single
      (SpinOne.amplitude_of_splitting h₄ hG.conformal hG.single hB h₁)
    threePoint := SpinOne.threePoint_of_splitting h₄ hG.conformal hG.single hB h₁
    charge := charge_congr he (limit_charge hν hH ha)
  }

/-- The bond current is the continuum current, including overlapping tests. -/
theorem latticeCurrent_of_parts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (hG : IsSplitKernel K Δ B G) (hs : HasLatticeCorrelations ν (observable z) G) :
    IsLatticeCurrent ν S z μ K Δ (currentCoefficient B) G (single G) := by
  have hc := current_of_splitting hν hS h (currentKernel_of_parts hν hS h ht hB h₁ hG hs)
    (pairLimit_of_multiple hG.splitting)
  exact ⟨hc, hs, insertionLimit_of_twist hν hS h ht hs hc.agrees hc.measures hc.smooth⟩

/-- The spin pair measures the coefficient of the same current. -/
theorem measurement_of_parts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (hG : IsSplitKernel K Δ B G) (hs : HasLatticeCorrelations ν (observable z) G) :
    SpinPairMeasurement ν K Δ (currentCoefficient B) B G where
  positive := positive_spinOne hν hS h hB h₁
  spinOne := h₁
  coefficient := rfl
  splitting := hG.splitting
  axial := axial_tendsto hs
    (currentKernel_of_parts hν hS h ht hB h₁ hG hs).twoPoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly
end
