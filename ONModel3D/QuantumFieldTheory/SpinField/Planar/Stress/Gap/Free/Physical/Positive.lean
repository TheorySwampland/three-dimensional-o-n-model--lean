module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Grid

/-!
# Positive Gram matrices for all reflected words

A finite real combination has one common supporting half-space on
every sufficiently fine mesh. The reflection acts on each local
observable without any restriction on its internal color.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Tower.Charge.Magnetic.Mirror
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

theorem live_below (hn : Tendsto n atTop atTop) (Y : ι → PointSource n) (a : Row ι) :
    ∀ᶠ j in atTop, Grid.live Y a.letter a.center j ⊆
      {v | (Normal.axis 2).ht v ≤ (2 : ℤ) * height (n j)} := by
  have hh : ∀ᶠ j in atTop, ∀ i, Grid.sites a.center (n j) i 2 +
      ((Y (a.letter i)).r j : ℤ) ≤ height (n j) := by
    refine eventually_all.mpr fun i => ?_
    have hx := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Grid.sites_limit hn a.center) i) 2
    have hi := (hx.add ((Y (a.letter i)).support_vanishes hn)).eventually_lt
      (height_limit hn) (by simpa using a.below i)
    filter_upwards [hi] with j hj
    let b := mesh (n j)
    change b.val * (Grid.sites a.center (n j) i 2 : ℝ) +
      b.val * ((Y (a.letter i)).r j : ℝ) < b.val * height (n j) at hj
    rw [← mul_add] at hj
    exact_mod_cast ((mul_lt_mul_iff_right₀ b.property).mp hj).le
  filter_upwards [hh] with j hj
  intro v hv
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hv
  have hu' : u 2 ≤ ((Y (a.letter i)).r j : ℤ) :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 2)).2
  simp only [Set.mem_ofPred_eq,Normal.axis_ht,Pi.add_apply]
  have := hj i
  omega


variable {I : Type} [Fintype I]

def probe (Y : ι → PointSource n) (a : I → Row ι) (c : I → ℝ) (j : ℕ) : Observable :=
  fun ξ => ∑ i, c i * sample Y (a i) j ξ

theorem probe_nonneg (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (Y : ι → PointSource n) (a : I → Row ι) (c : I → ℝ) :
    ∀ᶠ j in atTop, 0 ≤ Tower.form ν (height (n j)) (probe Y a c j) (probe Y a c j) := by
  filter_upwards [eventually_all.mpr (fun i => live_below hn Y (a i))] with j hj
  let S := ⋃ i, Grid.live Y (a i).letter (a i).center j
  have hS : S.Finite := Set.finite_iUnion fun _ => Grid.live_finite ..
  have hs : S ⊆ {v | (Normal.axis 2).ht v ≤ (2 : ℤ) * height (n j)} := Set.iUnion_subset hj
  have hd : DependsOn (probe Y a c j) S := by
    intro ξ η he
    exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
      (Grid.live_depends Y (a i).letter (a i).center j fun v hv => he v (Set.mem_iUnion.mpr ⟨i,hv⟩))
  have hb : IsBoundedObservable (probe Y a c j) :=
    IsBoundedObservable.sum (fun i ξ => c i * sample Y (a i) j ξ)
      (fun i => (Grid.sample_bounded ..).smul _)
  have hl : IsLocalL2 ν.toMeasure S (probe Y a c j) := by
    obtain ⟨hm,C,hC⟩ := hb
    exact ⟨hm, MemLp.of_bound hm.aestronglyMeasurable C
      (.of_forall fun ξ => (Real.norm_eq_abs _).trans_le (hC ξ)),hd⟩
  have h := Dipole.Reflection.scalar_nonneg (Threshold.reflected hν).1
    (Normal.axis 2) hS (.inl hs) hl
  rw [Normal.axis_mirror] at h
  exact h

theorem probe_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (a : I → Row ι) (c : I → ℝ) (j : ℕ) :
    Tower.form ν (height (n j)) (probe Y a c j) (probe Y a c j) =
      ∑ i, ∑ k, c i * c k * Tower.form ν (height (n j)) (sample Y (a i) j) (sample Y (a k) j) := by
  let σ := axisReflection 2 (2 * height (n j))
  let F (i k : I) : Observable := fun ξ => sample Y (a i) j ξ * sample Y (a k) j (ξ ∘ σ)
  have hb (i : I) : IsBoundedObservable (sample Y (a i) j) := Grid.sample_bounded ..
  have hi (i k : I) : Integrable (F i k) ν.toMeasure :=
    ((hb i).mul ((hb k).reindex σ)).integrable ν
  have he (ξ : SpinConfiguration 2) :
      probe Y a c j ξ * probe Y a c j (ξ ∘ σ) = ∑ i, ∑ k, c i * c k * F i k ξ := by
    rw [probe,probe,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by unfold F; ring
  change (∫ ξ, probe Y a c j ξ * probe Y a c j (ξ ∘ σ) ∂ν.toMeasure) = _
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    fun k _ => (hi i k).const_mul (c i * c k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun k _ => (hi i k).const_mul (c i * c k))]
  simp only [integral_const_mul]
  rfl

theorem positive (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto n atTop atTop)
    (hj : PointSource.Joint ν Y H) (hθ : ∀ i j, (Y (θ i)).X j = Tower.flip ((Y i).X j)) :
    PositiveForm (gram H θ) where
  symm a b := tendsto_nhds_unique (form_limit hn hj hθ a b)
    ((form_limit hn hj hθ b a).congr fun _ =>
      Tower.form_comm hν _ (Grid.sample_bounded ..) (Grid.sample_bounded ..))
  nonneg a c := by
    have ht := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
      fun k _ => (form_limit hn hj hθ (a i) (a k)).const_mul (c i * c k)
    exact ge_of_tendsto ht ((probe_nonneg hν hn Y a c).mono fun j h =>
      h.trans_eq (probe_square ν Y a c j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
