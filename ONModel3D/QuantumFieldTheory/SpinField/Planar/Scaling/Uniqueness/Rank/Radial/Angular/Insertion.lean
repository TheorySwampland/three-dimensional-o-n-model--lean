module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Flow

/-! The annular two-copy insertion. Both integrals act on the full
completed tensor product, and only distinct paired points are needed
in the double integral. -/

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

open Thermal.Dose.Neutral.Dipole (vacuum flow_vacuum)
open Double (both)

namespace Profile

variable (r : Profile K Δ) (hu : Δ ≤ 3/4) (W : Window s)
    {κ : Location → ℝ} (hκ : Continuous κ)

include hκ in
theorem first_integral :
    Averaged (volume.restrict W.site) (r.first s κ) := by
  obtain ⟨M,hM,he⟩ := W.edge_bound Δ
  exact r.first_of_bound W hκ hM he

include hκ hu in
theorem second_integral :
    Averaged (volume.restrict W.clear) (r.second s κ) := by
  obtain ⟨M,hM,he⟩ := W.edge_bound Δ
  exact r.second_of_bound W hκ hM he
    (pair_integrable (lt_trans (by norm_num) r.lower) hu _ _ W.compact_left W.compact_right)

def insertion (t : ℝ) : Copies K Δ →L[ℝ] Copies K Δ :=
  let D := flow (magneticExtension K) Δ s
  series (both D D) (r.first_integral W hκ).total (r.second_integral hu W hκ).total t

theorem insertion_apply (t : ℝ) (v : Copies K Δ) :
    let D := flow (magneticExtension K) Δ s
    r.insertion hu W hκ t v = both D D v +
      (2*t) • (∫ p in W.site, κ p • r.linear s p v) +
      t^2 • (∫ u in W.clear, (κ u.1 * κ u.2) • r.quadratic s u v) := by
  rfl

theorem insertion_zero (v : Copies K Δ) :
    let D := flow (magneticExtension K) Δ s
    r.insertion hu W hκ 0 v = both D D v := by
  simp [insertion_apply]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
