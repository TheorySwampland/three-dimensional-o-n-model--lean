module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Atom

/-! Restrict a new bond table to the previous region before testing
the next stopping condition. The conditional probability is preserved
pointwise in the spins, and hence also in the shared-spin experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

open Classical Finset

variable {A D : Finset Site}

def row (S : Finset (BondState A)) (σ : Spins) := ∑ u ∈ S, kernel u σ

def mass (μ : Spatial.Law) (S : Finset (BondState A)) := ∑ u ∈ S, Band.weight μ u

theorem row_continuous (S : Finset (BondState A)) : Continuous (row S) :=
  continuous_finsetSum _ fun _ _ => continuous_kernel _

theorem row_nonneg (S : Finset (BondState A)) (σ : Spins) : 0 ≤ row S σ :=
  sum_nonneg fun _ _ => kernel_nonneg ..

theorem row_all (A : Finset Site) : row (univ : Finset (BondState A)) = fun _ => 1 :=
  funext (sum_kernel A)

theorem mass_integral (μ : Spatial.Law) (S : Finset (BondState A)) :
    mass μ S = ∫ σ, row S σ ∂μ.toMeasure :=
  (integral_finsetSum _ (fun u _ => Spatial.integrable μ (continuous_kernel u))).symm

theorem mass_nonneg (μ : Spatial.Law) (S : Finset (BondState A)) : 0 ≤ mass μ S :=
  sum_nonneg fun _ _ => Band.weight_nonneg ..

theorem mass_le (μ : Spatial.Law) {S T : Finset (BondState A)} (hst : S ⊆ T) :
    mass μ S ≤ mass μ T :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => Band.weight_nonneg ..

def extend (h : A ⊆ D) (S : Finset (BondState A)) :=
  univ.filter fun v : BondState D => Band.subtable h v ∈ S

theorem row_extend (h : A ⊆ D) (S : Finset (BondState A)) : row (extend h S) = row S := by
  funext σ
  have hm (v : BondState D) (hv : v ∈ extend h S) : Band.subtable h v ∈ S :=
    (mem_filter.mp hv).2
  rw [row,← sum_fiberwise_of_maps_to (g := Band.subtable h) hm,row]
  refine sum_congr rfl fun u hu => ?_
  rw [← Band.marginal_kernel h u]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [extend,mem_filter,mem_univ,true_and]
  exact ⟨And.right,fun he => ⟨he.symm ▸ hu,he⟩⟩

theorem mass_extend (μ : Spatial.Law) (h : A ⊆ D) (S : Finset (BondState A)) :
    mass μ (extend h S) = mass μ S := by
  rw [mass_integral,mass_integral,row_extend]

structure Track (U : Finset Site) where
  domain : ℕ → Finset Site
  wall : ℕ → Finset Site
  nested : ∀ i, domain i ⊆ domain (i+1)

namespace Track

variable {U : Finset Site} (t : Track U)

def live : (i : ℕ) → Finset (BondState (t.domain i))
  | 0 => univ
  | i+1 => (extend (t.nested i) (live i)).filter (Arm.Bad U (t.wall (i+1)))

def hit (i : ℕ) : Finset (BondState (t.domain (i+1))) :=
  (extend (t.nested i) (t.live i)).filter (fun ω => ¬ Arm.Bad U (t.wall (i+1)) ω)

theorem success (i : ℕ) {u : BondState (t.domain (i+1))} (hu : u ∈ t.hit i) :
    ¬ Arm.Bad U (t.wall (i+1)) u :=
  (mem_filter.mp hu).2

theorem split (i : ℕ) : row (t.live i) = row (t.live (i+1)) + row (t.hit i) := by
  rw [← row_extend (t.nested i),live,hit]
  funext σ
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem hit_le (μ : Spatial.Law) (i : ℕ) : mass μ (t.hit i) ≤ mass μ (t.live i) :=
  (mass_le μ (filter_subset _ _)).trans_eq (mass_extend μ (t.nested i) _)

theorem live_le (Λ : Finset Site) (i : ℕ) :
    mass (XY.freeLaw betaChi Λ) (t.live (i+1)) ≤
      Arm.loss Λ (t.domain (i+1)) U (t.wall (i+1)) := by
  rw [live]
  exact mass_le (XY.freeLaw betaChi Λ) (filter_subset_filter _ (subset_univ _))

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
