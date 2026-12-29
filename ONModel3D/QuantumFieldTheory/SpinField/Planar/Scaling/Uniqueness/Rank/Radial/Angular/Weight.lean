module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Series

/-! The replica polynomial has one copy of a real test weight in
its first coefficient and two copies in its quadratic coefficient.
Both coefficients have strong vector integrals under the scalar edge
bound on the compact windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Profile

variable (r : Profile K Δ) (W : Window s) {M : ℝ}
    {κ : Location → ℝ} (hκ : Continuous κ)

def first (s : ℝ) (κ : Location → ℝ) (p : Location) :=
  κ p • r.linear s p

def second (s : ℝ) (κ : Location → ℝ) (u : Location × Location) :=
  (κ u.1 * κ u.2) • r.quadratic s u

include hκ in
theorem first_of_bound (hM : 1 ≤ M)
    (he : ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M) :
    Averaged (volume.restrict W.site) (r.first s κ) := by
  obtain ⟨C,hC⟩ := W.site_compact.exists_bound_of_continuousOn hκ.continuousOn
  refine ⟨_,average_weighted (r.linear s) κ (fun _ => rate Δ (4*M)^4) (M := C)
    W.site_compact.measurableSet (integrableOn_const W.site_compact.measure_lt_top.ne)
    (r.linear_le W hM he) hκ.continuousOn ?_ (r.linear_on W)⟩
  intro p hp
  exact (Real.norm_eq_abs _).symm.trans_le (hC p hp)

include hκ in
theorem second_of_bound (hM : 1 ≤ M)
    (he : ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M)
    (hi : IntegrableOn (fun u : Location × Location =>
      cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2) W.square) :
    Averaged (volume.restrict W.clear) (r.second s κ) := by
  have ht : Continuous (fun u : Location × Location => κ u.1 * κ u.2) :=
    (hκ.comp continuous_fst).mul (hκ.comp continuous_snd)
  obtain ⟨C,hC⟩ := W.square_compact.exists_bound_of_continuousOn ht.continuousOn
  have hs : W.clear ⊆ W.square := Set.inter_subset_left
  refine ⟨_,average_weighted (r.quadratic s) (fun u => κ u.1 * κ u.2)
    (fun u => rate Δ (4*M)^8 * (cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2))
    (M := C) W.clear_measurable ((hi.mono_set hs).const_mul _)
    (r.quadratic_le W hM he) ht.continuousOn ?_ (r.quadratic_on W)⟩
  intro p hp
  exact (Real.norm_eq_abs _).symm.trans_le (hC p hp.1)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
