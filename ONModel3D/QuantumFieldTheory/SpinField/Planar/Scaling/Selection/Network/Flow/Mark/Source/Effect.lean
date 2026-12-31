module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Observation

/-! Track a polynomial observation only in degrees zero and one. Constants times exterior observations are still exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β J : Type} [CommRing J] {L : Space J →ₗ[J] J}
    {f : α → Leg} {w : Multiset α} {t : α}

def Effect (L : Space J →ₗ[J] J) (n : ℕ) (k : Space J → J) : Prop :=
  (n = 0 → ∃ a, ∀ y, k y = a) ∧
    (n = 1 → ∃ V ∈ outside L, ∀ y, k y = V y)

namespace Effect

variable {k l : Space J → J} {m n : ℕ}

theorem constant (a : J) : Effect L 0 (fun _ => a) :=
  ⟨fun _ => ⟨a,fun _ => rfl⟩,fun h => (Nat.zero_ne_one h).elim⟩

theorem exterior {V : Space J →ₗ[J] J} (h : V ∈ outside L) :
    Effect L 1 (fun y => V y) :=
  ⟨fun h => (Nat.one_ne_zero h).elim,fun _ => ⟨V,h,fun _ => rfl⟩⟩

theorem mul (hk : Effect L m k) (hl : Effect L n l) :
    Effect L (m+n) (fun y => k y * l y) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hk.1 (by omega)
    obtain ⟨b,hb⟩ := hl.1 (by omega)
    exact ⟨a*b,fun y => by dsimp only; rw [ha,hb]⟩
  intro h
  rcases show m = 0 ∨ n = 0 by omega with hm|hn
  · obtain ⟨a,ha⟩ := hk.1 hm
    obtain ⟨V,hV,he⟩ := hl.2 (by omega)
    exact ⟨a • V,(outside L).smul_mem a hV,fun y => by
      dsimp only; rw [ha,he,LinearMap.smul_apply,smul_eq_mul]⟩
  obtain ⟨a,ha⟩ := hl.1 hn
  obtain ⟨V,hV,he⟩ := hk.2 (by omega)
  exact ⟨a • V,(outside L).smul_mem a hV,fun y => by
    dsimp only; rw [ha,he,LinearMap.smul_apply,smul_eq_mul,mul_comm]⟩

theorem product {m : Multiset β} {f : Space J → β → J} {d : β → ℕ}
    (h : ∀ i ∈ m, Effect L (d i) (fun y => f y i)) :
    Effect L (m.map d).sum (fun y => (m.map (f y)).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa only [Multiset.map_zero,Multiset.sum_zero,Multiset.prod_zero] using
      (constant (L := L) 1)
  | cons i m ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (h i (Multiset.mem_cons_self _ _)).mul (ih fun j hj => h j
      (Multiset.mem_cons.mpr (Or.inr hj)))

theorem sum {ι : Type} [Fintype ι] {k : ι → Space J → J}
    (h : ∀ i, Effect L 1 (k i)) :
    ∃ V ∈ outside L, ∀ y, (∑ i, k i y) = V y := by
  choose v hv he using fun i => (h i).2 rfl
  exact ⟨∑ i, v i,Submodule.sum_mem _ (fun i _ => hv i),fun y => by
    rw [LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => he i y⟩

end Effect

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
