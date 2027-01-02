module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System

/-! An open state is a linear combination of calibrated products if all linear readers agreeing on those products agree on the state. This formulation permits arbitrary linear cancellations between templates. -/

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

def Known (ok : Leg → Prop) (P : ℕ) (w : Multiset Leg) : Prop :=
  w.card ≤ P ∧ ∀ z ∈ w, ok z

def Matches (ok : Leg → Prop) (V : Leg → Ω → Direction) (P : ℕ)
    (x : Space Direction) (f : Ω → Direction) : Prop :=
  ∀ L : Space Direction →ₗ[Direction] Direction,
  ∀ H : (Ω → Direction) →ₗ[Direction] Direction,
    (∀ w : Multiset Leg, Known ok P w →
      L ((w.map (token Direction)).prod) = H ((w.map V).prod)) → L x = H f

theorem primitive {w : Multiset Leg} (hw : Known ok P w) :
    Matches ok V P (w.map (token Direction)).prod (w.map V).prod :=
  fun _ _ h => h w hw

theorem product {ι : Type} [Fintype ι] (a : ι → Leg)
    (hn : Fintype.card ι ≤ P) (ha : ∀ i, ok (a i)) :
    Matches ok V P (∏ i, token Direction (a i)) (∏ i, V (a i)) := by
  let w := (univ : Finset ι).val.map a
  have hw : Known ok P w := by
    refine ⟨by simpa [w] using hn,?_⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact ha i
  have he := primitive (V := V) hw
  unfold w at he
  rw [Multiset.map_map,Multiset.map_map] at he
  exact he

theorem Matches.sub (hx : Matches ok V P x f) (hy : Matches ok V P y g) :
    Matches ok V P (x-y) (f-g) := by
  intro L H h
  rw [map_sub,map_sub,hx L H h,hy L H h]

theorem Matches.smul (hx : Matches ok V P x f) (c : Direction) :
    Matches ok V P (c • x) (c • f) := by
  intro L H h
  rw [map_smul,map_smul,hx L H h]

theorem total {ι : Type} [Fintype ι] {a : ι → Space Direction} {v : ι → Ω → Direction}
    (h : ∀ i, Matches ok V P (a i) (v i)) :
    Matches ok V P (∑ i, a i) (∑ i, v i) := by
  intro L H h'
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => h i L H h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Moment
end
