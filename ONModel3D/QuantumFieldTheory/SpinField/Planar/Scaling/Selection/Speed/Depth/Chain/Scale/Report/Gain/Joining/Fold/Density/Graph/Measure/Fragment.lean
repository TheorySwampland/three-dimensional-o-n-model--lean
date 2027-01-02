module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment

/-! Opening a marked chain takes a consecutive set of its levels. Recover the index of every remaining printed letter in the original chain, with its full geometric scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Critical (Spacing)
open Magnetic.Word.Geometry (Allowed scene)
open Flow.Mark.Tree (data item item_draw)
open Flow.Slot (shrinkBy)
variable {v v₀ v₁ : Flow.Family} {i h : Item} {q : Leg} {d B : ℝ} {τ : Spacing}
    {a : Cut.Atom (Contact.form t)} {p : ℕ}

open Finset

theorem AtScale.fragment {A : ℝ} (hB : 1 < B)
    (hi : AtScale τ B i q d) (hf : Room.Fragment A B i h) :
    AtScale τ B h q d := by
  rcases i with i | ⟨z,r,n⟩
  · exact hf.plain rfl ▸ hi
  rcases h with h | ⟨z',r',n'⟩
  · exact False.elim ((Nat.lt_irrefl 0) (hf.chain (Nat.succ_pos n)))
  obtain ⟨j,hj,hd,hq,y,hy,he⟩ := hi
  obtain ⟨k,hk⟩ := hf.unit
  change r.val = r'.val * B^k at hk
  have hx : r.val * B^n ≤ r'.val * B^n' := hf.last
  rw [hk,mul_assoc,← pow_add] at hx
  have hl := (pow_le_pow_iff_right₀ hB).mp (le_of_mul_le_mul_left hx r'.property)
  have hz : z = z' := hf.same
  refine ⟨k+j,(Nat.add_le_add_left hj _).trans hl,?_,hq,y,hy,?_⟩
  · rw [hd,hk,mul_assoc,pow_add]
  exact he.trans (congrArg (· + d • y) hz)

def Tracked (F : Frame κ) (b : Book κ) (v₀ v : Flow.Family) (P : ℕ) : Prop :=
  ∃ S : Finset Leg, S.card ≤ P ∧ ∀ q d, Appears b.unit F.ratio.val v q d →
    q ∈ S ∨ Appears b.unit F.ratio.val v₀ q d

theorem tracked (F : Frame κ) (b : Book κ) (v₀ : Flow.Family) :
    Tracked F b v₀ v₀ 0 :=
  ⟨∅,card_empty.le,fun _ _ h => Or.inr h⟩

theorem Tracked.increase (h : Tracked F b v₀ v p) (hp : p ≤ P) :
    Tracked F b v₀ v P := by
  obtain ⟨S,hc,ht⟩ := h
  exact ⟨S,hc.trans hp,ht⟩

theorem Tracked.sub (h : Tracked F b v₀ v p)
    (hf : ∀ k : Fin v₁.1, ∃ l : Fin v.1, Room.Fragment F.protect F.ratio.val (v₁.2 k) (v.2 l)) :
    Tracked F b v₀ v₁ p := by
  obtain ⟨S,hc,ht⟩ := h
  refine ⟨S,hc,fun q d hq => ?_⟩
  obtain ⟨k,hk⟩ := hq
  obtain ⟨l,hl⟩ := hf k
  exact ht q d ⟨l,hk.fragment (one_lt_pow₀ F.period_gt F.long_pos) hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
