module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Silent

/-! Restart the attachment calculation at the first measured layer. The price sequence retains its original time index while the new register counts just the stopped sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}

open Translation.Packet (seedRegister)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {G : ℕ → Finset Site → ℝ → ℝ → Prop} {V : Finset Site} {i : ℕ}

def startsAt (A : Finset L.Index) (i : ℕ) (G : ℕ → Finset Site → ℝ → ℝ → Prop)
    (j : ℕ) (R : Register Site) (x z : ℝ) :=
  ∃ V, (∀ k, R.stops k = (sites A (i+k)).image (index 0 m)) ∧
    (∀ k, R.parent k = index 0 m) ∧ R.old j = V.image (index 0 m) ∧ G (i+j) V x z

theorem Carried.after (h : Carried A H E cost N B G) (hi : i ≤ N) :
    Transfers m H (fun j => E (i+j)) (fun j => cost (i+j)) (N-i) B (startsAt A i G) where
  finish R x z := by
    rintro ⟨V,_,_,_,hv⟩
    rw [Nat.add_sub_of_le hi] at hv
    exact h.finish V x z hv
  split j hj R x z := by
    rintro ⟨V,hs,hp,ho,hv⟩
    rcases h.split (i+j) (by omega) V x z hv with hh|⟨D,f,q,hq,hx,hn⟩
    · exact Or.inl hh
    have he : R.current j = (V ∪ sites A (i+j)).image (index 0 m) := by
      rw [Register.current,ho,hs]
      ext y
      simp only [mem_image,mem_union]
      grind
    right
    rw [he]
    refine ⟨D,f,q,hq,hx,fun p h₁ h₂ => ⟨_,hs,hp,?_,hn p h₁ h₂⟩⟩
    rw [advance_old,he,hp]

def primary (A : Finset L.Index) (i : ℕ) :=
  seedRegister m ((sites A i).image (index 0 m))

theorem primary_count (A : Finset L.Index) (i n : ℕ) :
    (∑ j ∈ range n, ((primary A i).stops j).card) ≤ A.card :=
  (Translation.Packet.seed_count ..).trans
    (card_image_le.trans (card_image_le.trans (card_filter_le ..)))

theorem primary_start (he : ∀ j, i < j → sites A j = ∅) (h : G i ∅ x z) :
    startsAt A i G 0 (primary A i) x z := by
  refine ⟨∅,?_,fun _ => rfl,?_,h⟩
  · intro k
    cases k with
    | zero => rfl
    | succ k =>
      change (if k+1 = 0 then (sites A i).image (index 0 m) else ∅) = _
      rw [ite_eq_right (Nat.succ_ne_zero _),he _ (by omega),image_empty]
  rw [Register.empty,image_empty]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
