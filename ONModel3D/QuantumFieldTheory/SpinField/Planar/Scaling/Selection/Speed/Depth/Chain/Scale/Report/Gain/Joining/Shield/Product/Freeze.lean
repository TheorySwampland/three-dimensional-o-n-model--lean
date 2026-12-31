module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Tilt

/-! Construct the common private calculation by fixing one representative
of each stopped word and replacing only the subsequent rows. Outside
the stopped word the two earlier histories need not coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

namespace Ordered

variable {I B B' X : Type} {A : I → Type} [∀ i, Fintype (A i)]
    {K : Ordered I A B} {K' : Ordered I A B'} {P Q S : Finset I}
    {r : (∀ i, A i) → X}

def patch (S : Finset I) (w z : ∀ i, A i) (i : I) := if i ∈ S then w i else z i

structure Fence (K : Ordered I A B) (P S : Finset I) (r : (∀ i, A i) → X) : Prop where
  closed : K.Closed P
  apart : Disjoint P S
  reads : ∀ w z, (∀ i ∈ P, w i = z i) → r w = r z
  local_row : ∀ i ∈ S, ∀ b c w z, r w = r z → (∀ j ∈ S, w j = z j) →
    K.kernel i b w = K.kernel i c z

namespace Fence

variable (h : K.Fence P S r) (b : B) (hr : Function.Surjective r)

include h in
theorem fixed (x : X) (w : ∀ i, A i) :
    r (patch S w (Function.surjInv hr x)) = x := by
  refine (h.reads _ (Function.surjInv hr x) (fun i hi => ?_)).trans (Function.surjInv_eq hr _)
  exact ite_eq_right (disjoint_left.mp h.apart hi)

def frozen (K : Ordered I A B) (S : Finset I) (b : B) (hr : Function.Surjective r) :
    Ordered I A X where
  level := K.level
  kernel i x w := K.kernel i b (patch S w (Function.surjInv hr x))
  earlier := by
    intro i x w z he
    exact K.earlier i b _ _ fun j hj => by simp only [patch,he j hj]

include h in
theorem feeds : K.Feeds (frozen K S b hr) P S r where
  order := rfl
  input := h.closed
  output := by
    intro x i _ w z he
    have hp : patch S w (Function.surjInv hr x) = patch S z (Function.surjInv hr x) := by
      funext j
      by_cases hj : j ∈ S
      · simp only [patch,ite_eq_left hj,he j hj]
      simp only [patch,ite_eq_right hj]
    exact congrArg (K.kernel i b) hp
  apart := h.apart
  reads := h.reads
  row := fun c w i hi => h.local_row i hi c b w _ (h.fixed hr _ _).symm
    (fun j hj => (ite_eq_left hj).symm)

include h in
theorem second (h' : K'.Fence Q S r) (ho : K.level = K'.level)
    (he : ∀ i ∈ S, ∀ c w, K'.kernel i c w = K.kernel i b w) :
    K'.Feeds (frozen K S b hr) Q S r where
  order := ho
  input := h'.closed
  output := (h.feeds b hr).output
  apart := h'.apart
  reads := h'.reads
  row c w i hi := (he i hi c w).trans ((h.feeds b hr).row b w i hi)

end Fence

end Ordered

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
