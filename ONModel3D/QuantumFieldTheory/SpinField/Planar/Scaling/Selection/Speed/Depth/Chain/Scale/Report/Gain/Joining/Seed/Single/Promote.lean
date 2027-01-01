module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Top

/-! Assign a single root task to each original pixel. Its center
and its nominal scale are exactly those of that pixel on the
unexpanded layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

def node (k : ℕ) (p : Pixel L) : ↥(L.grow (k+1)).nodes :=
  ⟨(k,L.slot (.inl p)),by
    have h := (L.grow (k+1)).closed k p.1.val ((L.priced k p.1.val).mpr p.1.property) p.2
    rw [L.below (Nat.lt_succ_self k)] at h
    exact h⟩

theorem node_injective (k : ℕ) : Function.Injective (node (L := L) k) := by
  intro p q he
  exact Sum.inl.inj (L.slot_unique (j := .inl p) (k := .inl q) rfl
    (congrArg Prod.snd (congrArg Subtype.val he)))

def pixel (u : T₀) : Pixel L :=
  match u with
  | ⟨.inl p,_⟩ => p
  | ⟨.inr _,h⟩ => False.elim (Nat.not_succ_le_zero _ h.1)

theorem pixel_eq (u : T₀) : u.val = .inl (pixel u) := by
  rcases u with ⟨p|⟨z,i⟩,h⟩
  · rfl
  exact (Nat.not_succ_le_zero _ h.1).elim

def up : T₀ ↪ T₁ where
  toFun u := ⟨.inr (node k (pixel u),none),le_rfl,by
    have h := u.property.2
    rw [pixel_eq] at h
    simpa only [point,source,Layout.level,scope,node,Layout.slot,size_self,sub_self,mul_zero,add_zero]
      using h⟩
  inj' := by
    intro u u' he
    have hn := node_injective k (congrArg Prod.fst (Sum.inr.inj (congrArg Subtype.val he)))
    exact Subtype.ext ((pixel_eq u).trans ((congrArg Sum.inl hn).trans (pixel_eq u').symm))

theorem same (u : T₀) :
    point (L₁) ℓ (k+1) (source (up u).val) = point L (w) 0 (source u.val) := by
  have hs : source u.val = .inl (pixel u) := by rw [pixel_eq]; rfl
  rw [hs]
  change Lattice.axis (size m ℓ (k+1) (k+1)) (L.slot (.inl (pixel u))) =
    Lattice.axis (size m (w) 0 0) (L.slot (.inl (pixel u)))
  rw [size_self,size_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
