module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft.Pairing

/-! A family of actual tree insertions satisfies the same testing relation as the original branch. The proof compares the two node equations before taking the product of roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft

open Network Network.Flow
open Network.Flow.Mark.Tree
open Finset
open scoped Classical

variable {A B : ℝ} {s : Finset Item} {i j : Item} {p : Option Item} {C : Item → Prop}

set_option maxHeartbeats 900000

variable {ι X Y : Type} [CommMonoid X] [CommMonoid Y]
    {K : X → (ι → Y) → Prop} {H : X → (ι → Y) → Prop} {z : ι → Y}
    {x : Item → X} {v : ι → Item → Y}
local notation "t₀" => children A B s p
local notation "F₀" => product A B s x p
local notation "G₀" => (fun a => product A B s (v a) p)
local notation "J₀" => (fun a => product A B s (v a) p * insertAt A B s C (z a) p)
local notation "P₀" => (fun i => (¬C i → K (x i) (fun a => v a i)) ∧
  (C i → H (x i) (fun a => v a i)))

variable (h : Pairing K H z) (ha : 1 ≤ A) (hb : 1 ≤ B) (h₀ : Path A B s C)
    {f : Item → X → X} {g : Item → Y → Y}
    (hf : ∀ i ∈ s, ¬C i → ∀ a b, K a b → K (f i a) (fun j => g i (b j)))
    (hg : ∀ i ∈ s, C i → ∀ a b, H a b → H (f i a) (fun j => g i (b j)))

include h ha hb h₀ hf hg

theorem Pairing.solves (hs : Solves A B s f x)
    (ht : ∀ j, Solves A B s (plug A B s C g (z j)) (v j)) :
    ∀ i ∈ s, (¬C i → K (x i) (fun a => v a i)) ∧
      (C i → H (x i) (fun a => v a i)) := by
  refine branch_induction ha hb fun i hi ih => ?_
  have he : (fun a => v a i) = fun a =>
      g i (Network.Flow.Mark.Tree.product A B s (v a) (some i) *
        insertAt A B s C (z a) (some i)) := funext fun a => ht a i hi
  rw [hs i hi,he]
  exact ⟨fun hc => hf i hi hc _ _ (h.outside h₀ ih hc),
    fun hc => hg i hi hc _ _ (h.inside h₀ ih ha hb
      (fun _ hj => Option.some.inj hj ▸ hi) hc)⟩

theorem Pairing.forest {a : X} {b : ι → Y}
    (hs : Evaluates A B f s a) (ht : ∀ k, Encloses A B s C g (z k) (b k)) :
    H a b := by
  obtain ⟨x,hx,rfl⟩ := hs
  choose Y₀ he hb₀ using ht
  choose v hv hy using he
  have he' : b = fun k => Network.Flow.Mark.Tree.product A B s (v k) none *
      insertAt A B s C (z k) none := by
    funext k
    rw [hb₀ k,hy k]
  rw [he']
  refine h.inside h₀ (fun i hi => ?_) ha hb (fun _ he => nomatch he) trivial
  exact h.solves ha hb h₀ hf hg hx hv i (mem_children.mp hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Graft
end
