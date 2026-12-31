module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate.Event

/-! # Ordinary plate bounds for separated time events -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Plate (Event Horizontal Bounded)
open scoped Matrix.Norms.L2Operator

/-- Events whose cuts lie in the chosen ordinary interval give a bounded
plate when the incident regions at any common cut are disjoint. -/
theorem ordinary_bound (β : Length.Band) {n : ℕ} {T m b : ℕ+} {I : Type*} (S : Finset I) (E : I → Event n)
    (a : ℤ) (h : ℕ) {p : ℝ}
    (htime : ∀ i ∈ S, ∃ k : ℕ, k < h ∧ ((E i).time : ZMod T.val) = (a : ZMod T.val)+k)
    (hinj : ∀ i ∈ S, Set.InjOn ((E i).pose.reduce m b) ↑(E i).probe.region)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ((E i).time : ZMod T.val) = (E j).time →
      Disjoint ((E i).probe.region.image ((E i).pose.reduce m b))
        ((E j).probe.region.image ((E j).pose.reduce m b)))
    (hp : ‖Strip.Flat.layer β n m b‖ ≤ Real.exp p) :
    Bounded (Strip.Flat.layer β n m b) p a h (fun x : ZMod T.val → Flat.Layer n m b =>
      ∏ i ∈ S, value β (E i) x) := by
  have ht (i : ↥S) : ∃ k : Fin h, ((E i).time : ZMod T.val) = (a : ZMod T.val)+k.val := by
    obtain ⟨k,hk,hki⟩ := htime i i.property
    exact ⟨⟨k,hk⟩,hki⟩
  choose k hk using ht
  let M (i : ↥S) : Horizontal n h := ⟨(E i).probe,(E i).pose,k i,(E i).rev⟩
  have hs : ∀ i ∈ (Finset.univ : Finset ↥S), ∀ j ∈ (Finset.univ : Finset ↥S),
      i ≠ j → (M i).cut = (M j).cut →
      Disjoint ((M i).probe.region.image ((M i).pose.reduce m b))
        ((M j).probe.region.image ((M j).pose.reduce m b)) := by
    intro i _ j _ hij hcut
    change k i = k j at hcut
    refine hsep i i.property j j.property (fun e => hij (Subtype.ext e)) ?_
    rw [hk i, hk j, hcut]
  refine Bounded.of_read (fun x => ∏ i : ↥S, Horizontal.value β (M i) x) ?_ ?_
  · intro x
    rw [← Finset.attach_eq_univ, ← Finset.prod_attach S (fun i => value β (E i) x)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hzero : Light.Slab.Plate.read x a h (k i).castSucc = x ((E i).time : ZMod T.val) := by
      rw [Light.Slab.Plate.read, Fin.val_castSucc, ← hk i]
    have hone : Light.Slab.Plate.read x a h (k i).succ = x (((E i).time : ZMod T.val)+1) := by
      rw [Light.Slab.Plate.read, Fin.val_succ, Nat.cast_succ, ← add_assoc, ← hk i]
    simp only [value, Horizontal.value, M, hzero, hone]
  · refine (Horizontal.open_bound β Finset.univ M (fun i _ => hinj i i.property) hs).trans ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Plate
end
