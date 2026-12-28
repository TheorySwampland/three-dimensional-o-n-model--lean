module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Activity

/-!
# Testing the two conserved tensors on the same magnetic words

The outer word represents a component of the passive primary. Its
low-energy projection is exact. Both divergences are tested on the
same annulus and the angular response is measured before taking
the limit of the three widths.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Lowest BoundedOrbit Primary angularVelocity angles)
open Insertion.Radial.Mirror (WeakDivergence RigidZero values)
open Stress.Visible.Spin (Covariant Family)
open Multiple.Expansion.Window
open Multiple.Expansion.Window.Table (ringRegion profile)
open WardFlux.Single (LocalLaw)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B p : ℝ}
    {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {A : Family (Table ι)} {D : Family (Table κ)} {C : Table τ}
    {V : Family (Space (magneticExtension K) Δ)} {v : Space (magneticExtension K) Δ}

theorem profile_testable (hl : MagneticLaw μ K Δ) (ha : ∀ i j, (A i j).valid)
    (hd : ∀ i j, (D i j).valid) (v : Space (magneticExtension K) Δ) :
    ∀ᶠ r in atBot, Testable (profile (magneticExtension K) Δ A D v r) := by
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  exact fun i j k l _ hα hs => Table.profile_integrable hl ha hd (r := r) hr hα hs v i j k l

theorem angle_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hLocal : LocalLaw (Shear.Single.ordered K Δ B) K Δ)
    (hp : 9 < p) (he : ∀ i j, A i j = A j i) (hf : ∀ i j, D i j = D j i)
    (ha : ∀ i j, (A i j).Represents (magneticExtension K) Δ p (stressEntry K Δ B i j))
    (hd : ∀ i j, (D i j).Represents (magneticExtension K) Δ p (V i j))
    (hc : C.Represents (magneticExtension K) Δ p v) (hv : Lowest v)
    (hr : RigidZero (magneticExtension K) Δ V)
    {i j : Fin 3} (hij : i ≠ j) (k l : Fin 3) :
    ⟪v, angularVelocity (magneticExtension K) Δ i j (V k l)⟫_ℝ = 0 := by
  obtain ⟨g, hg, hcut, hne, hfa⟩ := exists_cut
  let P := profile (magneticExtension K) Δ A D v
  have hl := magneticLaw hν hS h
  have ht : ∀ᶠ r in atBot, Testable (P r) :=
    profile_testable hl (fun a b => (ha a b).valid) (fun a b => (hd a b).valid) v
  have hw : Weak atBot P := Table.left_weak hl hp ha hd hc (stress_weak hν hS h hLocal)
  have hw' : Weak atBot (fun r => exchange (P r)) :=
    fun f hs a b d => Table.right_weak hl hp ha hd hc hv hr.weak f hs b d a
  have hleft (r : Spacing) (a b c d) : P r a b c d = P r b a c d := by
    unfold P profile
    rw [he a b]
  have hright (r : Spacing) (a b c d) : P r a b c d = P r a b d c := by
    unfold P profile
    rw [hf c d]
  have hh := annular_of_weak ht hleft hright hw hw' hcut
    (fun R hR a b => Table.passive_limit hl hp ha hd hc hv hr g hg hcut R hR a b)
  have hrot := rotation_limit ht hcut (R := turn i j) (k := k) (l := l)
    (Table.active_limit hν hS h hLocal hp ha hd hc g hg hcut hne hfa hij k l)
  exact tendsto_nhds_unique hrot (hh.active (turn_skew i j) k l)

/-- A passive primary with zero rigid flux has zero angular response
against every represented primary vector. Test its shear component
against the rotation of its diagonal component. -/
theorem tensor_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hLocal : LocalLaw (Shear.Single.ordered K Δ B) K Δ)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : BoundedOrbit (magneticExtension K) Δ)
    {J : Family (Primary (magneticExtension K) Δ 3)}
    (hJ : Covariant (angles hc hb 3) J)
    (hr : RigidZero (magneticExtension K) Δ (values J)) :
    ∀ i j, J i j = 0 := by
  obtain ⟨ι, hι, A, he, ha⟩ := stress_table hν hS h ht 10 B
  obtain ⟨κ, hκ, D, hf, hd⟩ := symmetric_table hν hS h ht 10 (values J)
    (fun i j => congrArg Subtype.val (hJ.symmetric i j)) (fun i j => (J i j).property.1)
  refine Insertion.Radial.Mirror.tensor_zero_of_shear hc hb hJ ?_
  exact angle_zero hν hS h hLocal (by norm_num : (9:ℝ) < 10) he hf ha hd
    (hd 0 1) (J 0 1).property.2 hr (by decide : (0:Fin 3) ≠ 1) 0 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Collision
end
