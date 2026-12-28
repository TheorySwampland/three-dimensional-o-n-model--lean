module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Pair

/-! Realize all nonzero labels from a single family of unprojected
angular vectors. The separation radius is chosen only after these
realizations have been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (SimpleBottom PositivePlane)
open Selection.Threshold (Fiber)
open Wall.Separation

abbrev Label (Γ : Type*) [Zero Γ] := {a : Γ // a ≠ 0}

structure Sector (P : Fiber) (Γ : Type*) [AddCommGroup Γ] where
  charge : Label Γ → P.Charge
  adjoint : Label Γ → P.Charge
  distinct : Injective charge
  simple : ∀ k, SimpleBottom P (charge k)
  positive : ∀ k, 0 < P.bottom (charge k)
  equal : ∀ k, P.bottom (adjoint k) = P.bottom (charge k)

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ} {P : Fiber}
  {C : ℝ → Frame P l} {R : Label Γ → Requirement P l N}

namespace Sector

variable (H : Sector P Γ)

abbrev Family (C : ℝ → Frame P l) (R : Label Γ → Requirement P l N) :=
  ∀ k : Label Γ, Realization C (H.charge k) (H.adjoint k) (R k)

theorem realize [l.NeBot] (hn : Tendsto N l atTop) (hp : PositivePlane (C 1))
    (ht : Current.BoundedTwist) {S : Set P.E}
    (hs : ∀ k, P.ground (H.charge k) ∈ (Submodule.span ℝ S).topologicalClosure)
    (h : ∀ k, ∀ v ∈ S, ∃ A : Data C (H.charge k) (H.adjoint k) (R k),
      A.x.state 0 = P.project (H.charge k) v) :
    Nonempty (H.Family C R) :=
  ⟨fun k => Classical.choice ((available (hs k) (h k)).coupled hn
    (H.simple k) hp (H.equal k) (H.positive k).le ht)⟩

variable (Y : H.Family C R) (k : Label Γ)

def experiments (m : ℕ) : ℕ × ι → Γ → Wall.Pair :=
  lineup P H.charge (fun c => (Y c).K) m k.val (fun z => (Y k).Q (Axial.far m,z))

theorem target (m : ℕ) (z : ℕ × ι) :
    H.experiments Y k m z k.val = (Y k).Q (Axial.far m,z) :=
  congrFun Cross.target z

theorem contest (hn : Tendsto N l atTop) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ m in atTop, ∀ w : Filter (ℕ × ι), w ≤ atTop.curry l →
      Patch.Contest w (H.experiments Y k m) k.val (fun z => box ⌊t * N z.2⌋₊) :=
  competition (J := fun c => (Y c).K) hn ht k.property H.distinct
    (fun c => (Y c).prepared hn (H.positive c) (H.equal c)) (Y k).inner (Y k).outer

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
