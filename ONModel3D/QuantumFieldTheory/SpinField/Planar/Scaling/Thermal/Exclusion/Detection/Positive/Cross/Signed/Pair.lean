module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Lineup

/-! A normalized pair of original lattice sources, with all chosen
operator readings. The only sign used in the selection was the one
detected after heat evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (SimpleBottom PositivePlane)
open Selection.Threshold (Fiber)
open Delete

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {χ ψ : P.Charge} {R : Requirement P l N}

structure Realization (C : ℝ → Frame P l) (χ ψ : P.Charge) (R : Requirement P l N) where
  A : Data C χ ψ R
  s : ℝ
  M : ℝ
  K : Family N Axial.width
  Q : ℝ × ℕ × ι → Wall.Pair
  scale : 0 < s
  bound : 0 < M
  point : Point P χ l atTop N Axial.width (rescale s A.x) K M
  adj : Preparation P ψ l atTop N Axial.width (Axial.conjugate K) M
  retained : Retained A s K
  inner : Represents l atTop Axial.width (P.bottom χ) (sample K) Q
  outer : Exterior.Represents l atTop (Axial.shifted N K (P.bottom χ)) (P.bottom χ) Q
  near : Exterior.Near (Exterior.limits l atTop) (fun z => N z.2.2) Q (P.bottom χ)
  far : Exterior.Far (Exterior.limits l atTop) (fun z => N z.2.2) Q

theorem Available.coupled [l.NeBot] (h : Available C χ ψ R) (hn : Tendsto N l atTop)
    (hs : SimpleBottom P χ) (hp : PositivePlane (C 1))
    (he : P.bottom ψ = P.bottom χ) (hd : 0 ≤ P.bottom χ) (ht : Current.BoundedTwist) :
    Nonempty (Realization C χ ψ R) := by
  obtain ⟨A,hA⟩ := h.witness
  obtain ⟨s,hs',M,hm,K,hK,hb,hr⟩ := A.normalize hn hs hp hA (by rwa [he])
  obtain ⟨Q,hx,hy,h₁,h₂⟩ := Positive.pair (hK.preparation hd) hb he 2 ht hd hm.le hn
    Axial.width_limit (.of_forall Axial.width_pos)
  exact ⟨A,s,M,K,Q,hs',hm,hK,hb,hr,hx,hy,h₁,h₂⟩

namespace Realization

variable (Y : Realization C χ ψ R)

theorem prepared (hn : Tendsto N l atTop) (hd : 0 < P.bottom χ)
    (he : P.bottom ψ = P.bottom χ) :
    Prepared (fun m => C ((2:ℝ)^m)) χ Y.K :=
  Cross.prepared hd he Y.point Y.adj (Y.retained.grounded hn Y.point)

theorem mass (hn : Tendsto N l atTop) :
    Tendsto (fun z : ℕ × ℕ × ι => (source (Y.Q (Axial.far z.1,z.2))).real Set.univ)
      (atTop.curry (atTop.curry l)) (𝓝 1) :=
  Positive.mass hn Y.point (Y.retained.calibrated hn) Y.inner Y.outer

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
