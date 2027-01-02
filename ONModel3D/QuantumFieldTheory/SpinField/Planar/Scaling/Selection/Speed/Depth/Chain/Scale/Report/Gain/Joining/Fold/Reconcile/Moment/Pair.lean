module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Moment.Word

/-! Products of two calibrated states require only twice the largest individual template length. A word functional may use arbitrary other moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment

open Network Network.Flow Network.Flow.Mark TreeJet Finset
open WordJet (Direction)
open Critical (Spacing)
open scoped Classical

variable {Ω : Type} {ok : Leg → Prop} {V : Leg → Ω → Direction} {P : ℕ}
    {x y : Space Direction} {f g : Ω → Direction}
    {L : Space Direction →ₗ[Direction] Direction}

variable [Fintype Ω] {Q : Model Ω}

def Exact (ok : Leg → Prop) (V : Leg → Ω → Direction) (P : ℕ) (Q : Model Ω)
    (L : Space Direction →ₗ[Direction] Direction) : Prop :=
  ∀ w : Multiset Leg, Known ok P w →
    L ((w.map (token Direction)).prod) = Q.law (w.map V).prod

theorem Known.join {u v : Multiset Leg} (hu : Known ok P u) (hv : Known ok P v) :
    Known ok (P+P) (u+v) := by
  refine ⟨(Multiset.card_add ..).trans_le (Nat.add_le_add hu.1 hv.1),fun z hz => ?_⟩
  exact (Multiset.mem_add.mp hz).elim (hu.2 z) (hv.2 z)

theorem Exact.pair (h : Exact ok V (P+P) Q L)
    (hx : Matches ok V P x f) (hy : Matches ok V P y g) :
    L (x*y) = Q.law (f*g) := by
  refine hy (L.comp (LinearMap.mul Direction _ x)) (Relay.pairing Q f) ?_
  intro v hv
  change L (x*(v.map (token Direction)).prod) = Q.law (f*(v.map V).prod)
  rw [mul_comm x,mul_comm f]
  refine hx (L.comp (LinearMap.mul Direction _ (v.map (token Direction)).prod))
    (Relay.pairing Q (v.map V).prod) ?_
  intro u hu
  have he := h _ (hv.join hu)
  rw [Multiset.map_add,Multiset.map_add,Multiset.prod_add,Multiset.prod_add] at he
  exact he

def choose (ok : Leg → Prop) (V : Leg → Ω → Direction) (P : ℕ) (Q : Model Ω)
    (other : Multiset Leg → Direction) (w : Multiset Leg) : Direction :=
  if Known ok P w then Q.law (w.map V).prod else other w

theorem recover (other : Multiset Leg → Direction) :
    Exact ok V P Q (Cut.Free.functional (choose ok V P Q other)) := by
  intro w hw
  have he := Cut.Free.functional_product (choose ok V P Q other) id w
  rw [Multiset.map_id,choose,ite_eq_left hw] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment
end
