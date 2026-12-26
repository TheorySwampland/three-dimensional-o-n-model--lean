module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Couple
public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Test

/-! The sum of the coordinate moments measures the vector displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

def coord (f : C(Layer N L, SpinSpace N)) (i : Fin N) : C(Layer N L, ℝ) :=
  ⟨fun s => f s i, (EuclideanSpace.proj i).continuous.comp f.continuous⟩

def traced (β : ℝ) (f : C(Layer N L, SpinSpace N)) (m : ℕ) :=
  ∑ i, moment β (coord f i) m

theorem traced_eq (β : ℝ) (f : C(Layer N L, SpinSpace N)) (m : ℕ) :
    traced β f m = ∫ z, ⟪f z.1,f z.2⟫_ℝ ∂couple N L β m := by
  have hi (i : Fin N) : Integrable (fun z => coord f i z.1 * coord f i z.2) (couple N L β m) :=
    integrable_of_continuous _ (((coord f i).continuous.comp continuous_fst).mul
      ((coord f i).continuous.comp continuous_snd))
  simp only [traced,moment_couple]
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae <| ae_of_all _ fun z => ?_
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem traced_nonneg (hβ : 0 ≤ β) (ha : ∀ t, 0 ≤ wave a t)
    (f : C(Layer N L, SpinSpace N)) :
    0 ≤ form (traced β f) a := by
  unfold traced
  rw [form_sum]
  exact Finset.sum_nonneg fun _ _ => moment_nonneg hβ ha _

theorem traced_convex (hβ : 0 ≤ β) (f : C(Layer N L, SpinSpace N)) (m : ℕ) :
    2 * traced β f (m+1) ≤ traced β f m + traced β f (m+2) := by
  unfold traced
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => moment_convex hβ _ m

theorem traced_diff (β : ℝ) (hm : 0 < m) (f : C(Layer N L, SpinSpace N)) :
    form (traced β f) (diff m) = ∫ z, ‖f z.1 - f z.2‖^2 ∂pair N L β m := by
  rw [form_diff,displacement β hm f.continuous,traced,traced,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (increment β hm (coord f i)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
