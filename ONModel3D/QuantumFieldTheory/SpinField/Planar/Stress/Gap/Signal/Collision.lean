module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Square

/-!
# Magnetic collision control before constructing a lattice stress

A masked magnetic Riemann sum uses only convergence of moving magnetic
points. No limit hypothesis for a word containing a lattice tensor is
needed. Subtracting that sum from the full magnetic moment makes the
neighborhood of every pair collision uniformly negligible.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology InnerProductSpace

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m A r : ℕ} {X H : Observable}

open ContactGrid

variable {a : ℕ → Spacing} {g : Fin m → RealTest}

theorem uniform_kernel (hs : HasSpinKernelLimit ν z K m) (ha : Vanishing a)
    (l : Fin m → Fin 2) (hc : ContinuousOn (K m l) {y | Function.Injective y})
    {L : Set (Config 2 m)} (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y)
    (d : ℝ) (hd : 0 < d) :
    ∀ᶠ k in atTop, ∀ x : Fin m → Site, position (a k) ∘ x ∈ L →
      |spinKernel ν z (a k) l x - K m l (position (a k) ∘ x)| < d := by
  by_contra! hf
  have hrow (j : ℕ) : ∃ k, j ≤ k ∧ ∃ x : Fin m → Site, position (a k) ∘ x ∈ L ∧
      d ≤ |spinKernel ν z (a k) l x - K m l (position (a k) ∘ x)| := by
    obtain ⟨k, hk, hk'⟩ := (hf.and_eventually (eventually_ge_atTop j)).exists
    exact ⟨k, hk', hk⟩
  choose k hk x hx he using hrow
  obtain ⟨y, hy, φ, hφ, hl⟩ := hL.tendsto_subseq hx
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hg := hs l y (hi y hy) _ (ha.comp (ht.comp hφ.tendsto_atTop)) (x ∘ φ) hl
  have hK := (hc.continuousAt ((isOpen_injective_config m).mem_nhds (hi y hy))).tendsto.comp hl
  have hsub := (hg.sub hK).abs
  rw [sub_self, abs_zero] at hsub
  obtain ⟨i, hi⟩ := (hsub.eventually_lt_const hd).exists
  apply (he (φ i)).not_gt
  simpa only [spinKernel, spinWord, Finset.prod_mul_distrib, Fin.prod_const, integral_const_mul,
    spinMoment, Function.comp_apply] using! hi

theorem masked_grid (hs : HasSpinKernelLimit ν z K m) (ha : Vanishing a)
    (l : Fin m → Fin 2) (hc : ContinuousOn (K m l) {y | Function.Injective y})
    (hg : ∀ i, HasCompactSupport ⇑(g i)) (r : ℕ) :
    Tendsto (fun k => spinGrid ν z (a k) l g (pairMask m r)) atTop
      (𝓝 (∫ y, pairMask m r y * (K m l y * magneticWeight g y))) := by
  let f := fun y => pairMask m r y * magneticWeight g y
  have hF : Continuous f := (pairMask_smooth m r).continuous.mul (continuous_magneticWeight g)
  have hf : HasCompactSupport f := (compact_magneticWeight hg).mul_left (f := pairMask m r)
  have hi : ∀ y ∈ tsupport f, Function.Injective y :=
    fun y hy => pairMask_injective m r y (tsupport_mul_subset_left hy)
  have he (y) : pairMask m r y * (K m l y * magneticWeight g y) = f y * K m l y := by
    unfold f
    ring
  simp_rw [he]
  exact tendsto_gridSum ha hF hf hi hc (uniform_kernel hs ha l hc hf hi)

theorem collision_small (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a)
    (l : Fin m → Fin 2) (hg : ∀ i, HasCompactSupport ⇑(g i)) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ r in atTop, ∀ᶠ k in atTop,
      |spinGrid ν z (a k) l g (fun y => 1 - pairMask m r y)| < d := by
  have ht := tendsto_pairMask_integral (h.moments m l g hg).1
  have hs := spinKernelLimit_of_conformal hν hS h m
  filter_upwards [Metric.tendsto_nhds.mp ht d hd] with r hr
  rw [dist_comm, Real.dist_eq] at hr
  have hu := (tendsto_spinGrid hS h ha l hg).sub
    (masked_grid hs ha l (h.separated m l).1.continuousOn hg r)
  filter_upwards [hu.abs.eventually_lt_const hr] with k hk
  rw [spinGrid_sub ν z _ l hg (fun _ => 1)]
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
