module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Window.Flip

/-! A simultaneous coordinate half-turn transports valid
two- and four-point insertions to the rotated window without
changing their charge order. -/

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

open Thermal.Dose.Leg (half)
open Thermal.Dose

namespace Profile

variable (r : Profile K Δ)

theorem turn_insert (i : Fin 3) (q : Fin n → Bool) (hn : n ≤ 4) {z : Config 2 n}
    (h : Place s z) (v : Magnetic K Δ) :
    Leg.flip K Δ i (r.insert s q hn z v) = r.insert s q hn (half i ∘ z) (Leg.flip K Δ i v) := by
  let P := (h.slice q).turn i
  have ht : Place s (half i ∘ z) := ⟨P.good,P.pos,P.small,P.lower,P.upper⟩
  rw [r.insert_eq q hn h,r.insert_eq q hn ht]
  exact (r.action (h.slice q) hn).flip_map r.geometry i (r.action P hn) v

theorem turn_point (W : Window s) (i : Fin 3) {p : Location} (hp : p ∈ W.site)
    (v : Magnetic K Δ) :
    Leg.flip K Δ i (r.point s p v) = r.point s (turnPair i p) (Leg.flip K Δ i v) := by
  have hz : two (turnPair i p) = half i ∘ two p := by funext j; fin_cases j <;> rfl
  rw [point,point,hz]
  exact r.turn_insert i _ _ (W.pair hp) v

theorem turn_quad (W : Window s) (i : Fin 3) {u : Location × Location} (hu : u ∈ W.clear)
    (b : Bool) (v : Magnetic K Δ) :
    Leg.flip K Δ i (r.insert s (signs4 b) le_rfl (four u) v) =
      r.insert s (signs4 b) le_rfl (four (turnSquare i u)) (Leg.flip K Δ i v) := by
  have hz : four (turnSquare i u) = half i ∘ four u := by funext j; fin_cases j <;> rfl
  rw [hz]
  exact r.turn_insert i _ _ (W.quad hu.1 hu.2) v

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
