module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Point.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Family

/-!
# Smoothness of the single magnetic stress reading

A fixed translation and magnification put the spectator word outside
the unit sphere on a neighborhood. The radial stress vector is fixed,
and only the smooth magnetic state and its weight depend on positions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry MeasureTheory Scaling NonGaussian
open QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff RealInnerProductSpace
open Insertion.Radial

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ} {n : ℕ}

theorem split_inner_state {G : ScalarStressKernel 2 (Fin 2)} {t : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < t) (ht' : t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    splitStress G Δ B t A 0 (.inl ∘ l) y =
      (external l hy hd).scale Δ *
        ⟪splitState G Δ B t A, state G Δ l (inversion ∘ y)⟫ := by
  have he : state G Δ l (inversion ∘ y) = vector G Δ (external l hy hd) :=
    (vector_eq_state (G := G) (Δ := Δ) (external l hy hd)).symm
  rw [move_response hc ht ht' A B l hy hd, he, splitState, dite_eq_left ⟨ht, ht'⟩,
    combine, sum_inner]
  simp only [response, real_inner_smul_left, inner_vector hc]

theorem single_external (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) {y : Config 2 n} (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    single K Δ B A l (0,y) =
      (external l hy hd).scale Δ * ⟪stressState (magneticExtension K) Δ B A,
        state (magneticExtension K) Δ l (inversion ∘ y)⟫ := by
  have hi : Function.Injective (Fin.cons (0 : Point 2) y) :=
    Fin.cons_injective_iff.mpr ⟨by rintro ⟨i,hi⟩; exact exterior_ne hd i hi, hy⟩
  refine tendsto_nhds_unique (single_of_scaling hν hS h A B l (p := (0,y)) hi) ?_
  refine (((strong_of_scaling hν hS h A B).inner tendsto_const_nhds).const_mul _).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact (split_inner_state (magneticExtension_conformal hν hS h) ht.1 ht.2 A B l hy hd).symm

theorem single_magnify (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hr : 0 < r)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) {p : Point 2 × Config 2 n}
    (hp : Function.Injective (Fin.cons p.1 p.2)) (hd : ∀ i, 1 < radius (magnify r p i)) :
    single K Δ B A l p = r⁻¹ ^ (-(n : ℝ) * Δ - 3) *
      ((∏ i, radius (inversion (magnify r p i)) ^ (2 * Δ)) *
        ⟪stressState (magneticExtension K) Δ B A,
          state (magneticExtension K) Δ l (inversion ∘ magnify r p)⟫) := by
  have hc := magneticExtension_conformal hν hS h
  have hi := (Fin.cons_injective_iff.mp hp).2
  have hu := (strong_of_scaling hν hS h A B).comp (tendsto_width hr)
  refine tendsto_nhds_unique (single_of_scaling hν hS h A B l hp) ?_
  refine (((hu.inner tendsto_const_nhds).const_mul _).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, narrow_width hr] with t ht ht'
  rw [normalized_split hc hr ht ht' A B l p hi hd,
    split_inner_state hc (mul_pos hr ht) ht' A B l (magnify_injective hr hi) hd]
  rfl

theorem single_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    {p : Point 2 × Config 2 n} (hd : Function.Injective (Fin.cons p.1 p.2)) :
    ContDiffAt ℝ ∞ (single K Δ B A l) p := by
  have hj : Continuous fun q : Point 2 × Config 2 n =>
      (Fin.cons q.1 q.2 : Config 2 (n+1)) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd
  obtain ⟨L,hL,hm,hu⟩ := exists_compact_subset
    ((Fixed.Construction.isOpen_injective_config (n+1)).preimage hj) hd
  have hi : ∀ q ∈ L, Function.Injective (Fin.cons q.1 q.2) := fun _ hq => hu hq
  obtain ⟨r,hr,he⟩ := chart_size hL hi
  have hp := he p (interior_subset hm)
  let g := fun q : Point 2 × Config 2 n => inversion ∘ magnify r q
  have hg : Good (g p) :=
    (external l (magnify_injective hr (Fin.cons_injective_iff.mp hd).2) hp).good
  have hs : ContDiffAt ℝ ∞ g p := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hq : ContDiffAt ℝ ∞ (fun q : Point 2 × Config 2 n => magnify r q i) p := by
      unfold magnify
      fun_prop
    exact (UniqueCFT.Kelvin.inv_smooth (exterior_ne hp i)).comp p hq
  have hs₁ := (scale_smooth hg Δ Finset.univ).comp p hs
  have hs₂ := (state_smooth (magneticExtension_conformal hν hS h) l hg).comp p hs
  have hs₃ := (contDiffAt_const (c := stressState (magneticExtension K) Δ B A)).inner ℝ hs₂
  refine ((contDiffAt_const (c := r⁻¹ ^ (-(n : ℝ) * Δ - 3))).mul (hs₁.mul hs₃)).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hm] with q hq
  exact single_magnify hν hS h hr A B l (hi q hq) (he q hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
