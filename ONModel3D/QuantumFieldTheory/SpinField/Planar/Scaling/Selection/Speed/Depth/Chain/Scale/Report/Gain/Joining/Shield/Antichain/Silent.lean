module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Seed

/-! In the absence of earlier stops there is no attached component. Every such generation advances the original reading and its empty continuation without a price. -/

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

theorem unrooted (m : ℕ) (H : ℝ) (S : Objects) :
    Draw.attached m H S ∅ = {Draw.empty} := by
  ext p
  rw [mem_singleton]
  constructor
  · intro hp
    have hz : p.1 = ∅ := by
      by_contra hne
      obtain ⟨X,_,hh|⟨Y,hY,hn,_⟩⟩ :=
        (Draw.mem_attached.mp hp).2 _ Subset.rfl (ne_empty_iff_nonempty.mp hne)
      · exact (mem_filter.mp hh).2 (fun _ _ _ hy => (notMem_empty _ hy).elim)
      exact hn hY
    obtain ⟨D,v⟩ := p
    change D = ∅ at hz
    subst D
    exact congrArg (Sigma.mk (∅ : Objects)) (funext fun i => (notMem_empty _ i.property).elim)
  rintro rfl
  exact (mem_filter.mp (Draw.empty_mem m H S ∅ ∅)).1

theorem Carried.delay (h : Carried A H E cost N B G) (h₀ : G 0 ∅ x z)
    (hi : i ≤ N) (hs : ∀ j < i, sites A j = ∅) :
    (|x| ≤ B ∧ z = x) ∨ G i ∅ x z := by
  induction i with
  | zero => exact Or.inr h₀
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) (fun j hj => hs j (Nat.lt_succ_of_lt hj)) with hh|hg
    · exact Or.inl hh
    rcases h.split i hi ∅ x z hg with hh|⟨D,f,q,hq,hx,hn⟩
    · exact Or.inl hh
    have he := hs i (Nat.lt_succ_self _)
    have hmem := mem_filter.mp (Draw.empty_mem m H (E i) D ∅)
    have hv : (∅ ∪ sites A i).image (index 0 m) = ∅ := by rw [he,empty_union,image_empty]
    rw [hv,unrooted,sum_singleton,ite_eq_left hmem.2] at hx
    have hf : x = f Draw.empty := by
      simpa only [Draw.price_product,Draw.empty,prod_empty,one_mul] using hx
    rw [hv] at hn
    have ht := hn Draw.empty hmem.1 hmem.2
    have ho : Draw.output m Draw.empty.2 = ∅ := by simp [Draw.empty,Draw.output]
    rw [empty_union,ho] at ht
    exact Or.inr (by rw [hf,hq]; exact ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
