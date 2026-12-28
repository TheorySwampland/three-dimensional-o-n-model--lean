module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound.Expansion

/-!
# The bounded twist gives the lattice input

The bound for mixed words of bonds and spins gives S21 (3) for every
exponent above the magnetic dimension. Since this dimension is below
three quarters, there is an admissible exponent.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction hiding radius
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Field.CorrelationFunction
open Stress (position)
open PointSplitting (StrongLimit Probe site density)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ γ : ℝ} {G : Mixed} {L : Insertion}
  {a : ℕ → Spacing}

/-- One vanishing sequence suffices to identify the insertion. -/
def harmonic (j : ℕ) : Spacing := ⟨1 / ((j : ℝ) + 1), Nat.one_div_pos_of_nat⟩

theorem harmonic_vanishing : Vanishing harmonic := tendsto_one_div_add_atTop_nhds_zero_nat

theorem position_dist (b : Spacing) (x y : Site) :
    ‖position b x - position b y‖ ≤ b.val * dist x y := by
  have hb : 0 < b.val := b.property
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hb.le dist_nonneg)).mpr fun j => ?_
  change ‖b.val * (x j : ℝ) - b.val * (y j : ℝ)‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg hb.le]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  exact (Int.dist_eq (x j) (y j)).symm.trans_le (dist_le_pi_dist x y j)

/-- S21 (3) for one bond and an arbitrary magnetic word. -/
theorem bondBound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hγ : Δ < γ)
    (hγ' : γ < 3 / 2) : BondBound ν z γ := by
  refine BondBound.of_separation fun n i l _ => ?_
  obtain ⟨C, _, hC⟩ := Bound.nearest_bound hν hS h ht hγ hγ' (slots i l)
  refine ⟨C, hC.mono fun b hb p r _ hr hd => ?_⟩
  refine (hb p r (fun j => (hr j).1) (fun j => (hr j).2) fun j k hjk =>
    (hd j k hjk.symm).trans (position_dist b _ _)).trans_eq ?_
  rw [Fin.prod_univ_succ]
  rfl

theorem exists_exponent (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ Δ < γ ∧ γ < 3 / 4 := by
  obtain ⟨γ, h1, h2⟩ := exists_between h.upper
  exact ⟨γ, by linarith [h.lower], h1, h2⟩

/-- The nearest-neighbor current has the given continuum insertion as its
limit at every vanishing sequence of spacings. -/
theorem insertionLimit_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hG : HasLatticeCorrelations ν (observable z) G) (hL : RepresentsCurrent G L)
    (hm : HasLocalMeasures L)
    (hs : ∀ n (i : Fin 3) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
      ContDiff ℝ ∞ (L n i f)) (a : ℕ → Spacing) (ha : Vanishing a) :
    IsInsertionLimit ν (fun h σ => (z h).val • S h σ) a L := by
  obtain ⟨γ, h0, h1, h2⟩ := exists_exponent h
  exact raw_isInsertionLimit hS (bondBound hν hS h ht h1 (h2.trans (by norm_num))) h0 h2 hG hL
    hm hs a ha

/-- The divergence of the limiting insertion is the unit rotation at the
magnetic tests, for arbitrary overlaps. -/
theorem unitWard_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hG : HasLatticeCorrelations ν (observable z) G) (hL : RepresentsCurrent G L)
    (hm : HasLocalMeasures L)
    (hs : ∀ n (i : Fin 3) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
      ContDiff ℝ ∞ (L n i f)) : UnitWard μ L :=
  unitWard_of_limit hν hS h.convergence harmonic_vanishing
    (insertionLimit_of_twist hν hS h ht hG hL hm hs _ harmonic_vanishing)

/-- S21 (1) for the positive bond at its midpoint. -/
theorem bond_strongLimit_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hG : HasLatticeCorrelations ν (observable z) G)
    (hc : ∀ n l, ContinuousOn (G n l) {x | Function.Injective x}) (ha : Vanishing a) (i : Fin 3)
    {n : ℕ} (l : Fin n → Fin 2) :
    StrongLimit (fun k x => latticeCorrelation ν (PointSplitting.observable ν z k) (a k)
      (bondSlots i l) (fun j => site (a k) k (bondSlots i l j) (x j)))
      (fun k => density G l ((Probe.bond i).polarization k)) := by
  obtain ⟨γ, h0, h1, h2⟩ := exists_exponent h
  exact bond_strongLimit (bondBound hν hS h ht h1 (h2.trans (by norm_num))) h0 h2 hG hc ha i l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
