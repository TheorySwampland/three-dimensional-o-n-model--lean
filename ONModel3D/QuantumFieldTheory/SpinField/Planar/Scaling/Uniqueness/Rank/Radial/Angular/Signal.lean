module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Bound

/-! The first replica coefficient uses a common dipole in both
copies. The second coefficient averages the two possible orders of
the paired and oppositely paired insertions. -/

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

namespace Window

def clear (W : Window s) := W.square ∩ {u | Apart u}

theorem clear_measurable (W : Window s) : MeasurableSet W.clear :=
  W.square_compact.measurableSet.inter open_apart.measurableSet

end Window

namespace Profile

variable (r : Profile K Δ)

def point (s : ℝ) (p : Location) := r.insert s ![true,false] (by decide) (two p)

def linear (s : ℝ) (p : Location) := Double.both (r.point s p) (r.point s p)

def quadratic (s : ℝ) (u : Location × Location) :=
  r.mixture s (signs4 true) (signs4 false) le_rfl (four u)

theorem point_on (W : Window s) (v : Magnetic K Δ) :
    ContinuousOn (fun p => r.point s p v) W.site := by
  intro p hp
  exact (r.moving ![true,false] (by decide)
    (eventually_mem_nhdsWithin.mono fun _ h => W.pair h) (W.pair hp) (continuous_two.continuousWithinAt)).2 v

theorem linear_on (W : Window s) (v : Copies K Δ) :
    ContinuousOn (fun p => r.linear s p v) W.site := by
  intro p hp
  exact r.moving_diagonal ![true,false] (by decide)
    (eventually_mem_nhdsWithin.mono fun _ h => W.pair h) (W.pair hp)
    continuous_two.continuousWithinAt v

theorem quadratic_on (W : Window s) (v : Copies K Δ) :
    ContinuousOn (fun u => r.quadratic s u v) W.clear := by
  intro u hu
  have hs : ∀ᶠ w in 𝓝[W.clear] u, w ∈ W.clear := eventually_mem_nhdsWithin
  exact r.moving_mixture (signs4 true) (signs4 false) le_rfl
    (hs.mono fun _ h => W.quad h.1 h.2) (W.quad hu.1 hu.2)
    continuous_four.continuousWithinAt v

theorem linear_le (W : Window s) {M : ℝ} (hM : 1 ≤ M)
    (hc : ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M)
    (p : Location) (hp : p ∈ W.site) : ‖r.linear s p‖ ≤ rate Δ (4*M)^4 :=
  r.diagonal_bound hM (W.pair hp) (hc _ hp.1 _ hp.2)

theorem quadratic_le (W : Window s) {M : ℝ} (hM : 1 ≤ M)
    (hc : ∀ x ∈ W.left, ∀ y ∈ W.right, edge Δ x y ≤ M)
    (u : Location × Location) (h : u ∈ W.clear) :
    ‖r.quadratic s u‖ ≤ rate Δ (4*M)^8 *
      (cross Δ u.1.1 u.2.1 * cross Δ u.1.2 u.2.2) :=
  r.mixture_bound hM (W.quad h.1 h.2) (hc _ h.1.1.1 _ h.1.1.2) (hc _ h.1.1.1 _ h.1.2.2)
    (hc _ h.1.2.1 _ h.1.1.2) (hc _ h.1.2.1 _ h.1.2.2)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
