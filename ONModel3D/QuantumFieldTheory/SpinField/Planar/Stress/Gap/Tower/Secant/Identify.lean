module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Fade

/-!
# Identification of a secant in every separated word

The number of steps can be selected without any knowledge of
the other labels. A uniform estimate of the second difference
on a compact neighborhood controls the discrepancy of the secant
from the single lattice step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Secant

open Construction.Displacement (step step_mem InBox inBox_bounded rate rate_pos)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_shift)

variable {r k : ℕ} {B R v : ℝ}

variable {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {i : Fin 3} {a₀ : ℕ → Spacing} {q : Fin m × Fin 3}
    {x : ℕ → Fin m → Site} {y : Config 2 m} {F : ℕ → (Fin m → Site) → ℝ}

theorem secant_limit {d : ℕ → ℕ} (hd : Tendsto d atTop atTop)
    (hs : Tendsto (fun j => (a₀ j).val * d j) atTop (𝓝 0))
    (hb : Difference.LocallyBounded a₀ F [q,q])
    (hy : Function.Injective y) (hx : Tendsto (fun j => position (a₀ j) ∘ x j) atTop (𝓝 y))
    (h : Tendsto (fun j => differences (a₀ j) [q] (F j) (x j)) atTop (𝓝 b)) :
    Tendsto (fun j => (F j (x j + d j • Difference.step q) - F j (x j)) /
      ((a₀ j).val * d j)) atTop (𝓝 b) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_injective_config m).mem_nhds hy)
  obtain ⟨C, hC, hc⟩ := hb _ (isCompact_closedBall y δ) fun _ hm => hsub hm
  have hε := hs.mul_const C
  rw [zero_mul] at hε
  apply h.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hc, hd.eventually_gt_atTop 0, hs.eventually_lt_const (half_pos hδ),
    Metric.tendsto_nhds.mp hx _ (half_pos hδ)] with j hj hd' hs' hx'
  rw [dist_comm, Real.dist_eq, mul_comm (a₀ j).val]
  refine Difference.difference_secant (a₀ j) (F j) (x j) q [] hC
    (mul_pos (Nat.cast_pos.mpr hd') (a₀ j).property) fun t ht => ?_
  apply hj
  rw [Metric.mem_closedBall, Difference.position_shift]
  refine (dist_triangle _ (position (a₀ j) ∘ x j) y).trans ?_
  have ht' : (t:ℝ) * (a₀ j).val ≤ (a₀ j).val * d j := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) (a₀ j).property.le
  rw [add_comm (position (a₀ j) ∘ x j), dist_add_self_left, norm_smul, Difference.tangent_norm, mul_one,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (a₀ j).property.le)]
  linarith only [ht', hs', hx']


theorem word_diff (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing)
    {X Y : Fin m → Observable} (hb : ∀ j, IsBoundedObservable (X j))
    (k : Fin m) (i : Fin 3) (r : ℕ)
    (hy : Y k = diff a i r (X k)) (he : ∀ j, j ≠ k → Y j = X j) (x : Fin m → Site) :
    Transfer.productWord ν Y x =
      (Transfer.productWord ν X (x + r • Difference.step (k,i)) -
        Transfer.productWord ν X x) / (a.val * r) := by
  let y := x + r • Difference.step (k,i)
  have h₁ : Integrable (fun σ => ∏ j, X j (QFTInfra.LatticeMaximalCorrelation.translate (y j) σ)) ν.toMeasure :=
    (Transfer.group_bounded hb y _).integrable ν
  have h₂ : Integrable (fun σ => ∏ j, X j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) ν.toMeasure :=
    (Transfer.group_bounded hb x _).integrable ν
  rw [Transfer.productWord, Transfer.productWord, Transfer.productWord,
    ← integral_sub h₁ h₂, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun σ => ?_
  let E := Finset.univ.erase k
  have hY : (∏ j ∈ E, Y j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) = ∏ j ∈ E, X j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ) :=
    Finset.prod_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
  have hX : (∏ j ∈ E, X j (QFTInfra.LatticeMaximalCorrelation.translate (y j) σ)) = ∏ j ∈ E, X j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne := (Finset.mem_erase.mp hj).1
    simp [y, Difference.step, Pi.single_eq_of_ne hne]
  have hshift : shift (r • step i) (X k) (QFTInfra.LatticeMaximalCorrelation.translate (x k) σ) = X k (QFTInfra.LatticeMaximalCorrelation.translate (y k) σ) := by
    change shift (x k) (shift (r • step i) (X k)) σ = shift (y k) (X k) σ
    rw [shift_shift]
    simp [y, Difference.step, step]
  change (∏ j, Y j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) =
    ((∏ j, X j (QFTInfra.LatticeMaximalCorrelation.translate (y j) σ)) - ∏ j, X j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) / _
  rw [← Finset.mul_prod_erase _ (fun j => Y j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => X j (QFTInfra.LatticeMaximalCorrelation.translate (y j) σ)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => X j (QFTInfra.LatticeMaximalCorrelation.translate (x j) σ)) (Finset.mem_univ k),
    hY, hX, hy, diff, incr, Pi.smul_apply, Pi.sub_apply, hshift, smul_eq_mul]
  ring

theorem Represents.along (h : Represents V U i) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Represents (V.along hφ) (U.along hφ) i := by
  obtain ⟨r, hr, hh, he⟩ := h
  exact ⟨r ∘ φ, hr.comp hφ, hh.comp hφ, hφ.eventually he⟩

theorem Represents.acts (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ a, ∃ p : ℝ, (Y a).Degree p)
    (hj : PointSource.Joint ν Y H)
    {l l' : Fin m → ι} {k : Fin m} (h : Represents (Y (l k)) (Y (l' k)) i)
    (he : ∀ j, j ≠ k → l' j = l j) (hy : Function.Injective y) :
    H m l' y = fderiv ℝ (H m l) y (Difference.tangent (k,i)) := by
  choose p hp using hd
  obtain ⟨d, hd', hs, hdif⟩ := h
  let x := fun j => Stencil.site (mesh (n j)) ∘ y
  have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 y) :=
    Compact.representatives ha y
  have hb := (PointSource.reading_charts hν ht hn hp l).locallyBounded ha [(k,i),(k,i)]
  have h₁ := hj.converges tendsto_id l [(k,i)] x y hy hx
  rw [one_mul] at h₁
  have hl := secant_limit hd' hs hb hy hx h₁
  refine tendsto_nhds_unique (hj.tendsto l' hy hx) (hl.congr' ?_)
  filter_upwards [hdif] with j hdiff
  exact (word_diff ν (mesh (n j)) (X := fun a => (Y (l a)).X j)
    (Y := fun a => (Y (l' a)).X j) (fun a => (Y (l a)).bounded j) k i (d j)
    hdiff (fun a hne => by rw [he a hne]) (x j)).symm

end Secant

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
