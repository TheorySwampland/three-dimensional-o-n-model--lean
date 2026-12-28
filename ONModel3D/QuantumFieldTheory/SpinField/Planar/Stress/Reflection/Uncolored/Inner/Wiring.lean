module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Recovery
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Patch

/-!
# One common reflection for the whole exterior

Extend the representatives by one common value from the observed
wall to every site farther away. Each unobserved edge of the outer
annulus then sees the same reflection at both endpoints.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)
open StatisticalMechanics.LayerBridge.Twist NonGaussian
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {s b n : ℕ} {ω : BondState (window b s)} {q : Site → Site}

def Common (s : ℕ) (q : Site → Site) : Prop :=
  ∃ z, ∀ x ∉ box (s-1), q x = z

theorem wire (hb : 4*b < s) (h : ¬ TwoCrossings s (4*b+1) ω 1) :
    ∃ q : Site → Site, Representatives ω 1 s (4*b+1) q ∧ Common s q := by
  obtain ⟨q, hq⟩ := representatives (Angle.wall_nonempty (by omega)) h
  obtain ⟨z, hz⟩ := hq.common
  let f (x : Site) := if x ∈ box s then q x else z
  have he (x) (hx : x ∈ box s) : f x = q x := ite_eq_left hx
  have hc (x) (hx : x ∉ box (s-1)) : f x = z := by
    by_cases hi : x ∈ box s
    · exact (he x hi).trans (hz _ (Finset.mem_sdiff.mpr ⟨hi, hx⟩))
    · exact ite_eq_right hi
  refine ⟨f, ⟨?_, ?_, ?_, z, fun x hx => hc x (Finset.mem_sdiff.mp hx).2⟩, z, hc⟩
  · intro x
    by_cases hx : x ∈ box s
    · rw [he _ hx]
      exact hq.boundary _
    · obtain ⟨y, hy⟩ := Angle.wall_nonempty (by omega : 1 ≤ s)
      rw [show f x = z from ite_eq_right hx, ← hz _ hy]
      exact hq.boundary _
  · intro x hx
    rw [he x (Angle.box_le_box (by omega) (Finset.mem_sdiff.mp hx).1)]
    exact hq.contact x hx
  · intro x y hxy
    refine (Band.preserve (P := fun y => f x = f y) ?_ hxy).mp rfl
    intro e h
    obtain ⟨hx, hy⟩ := mem_internal.mp e.property
    have hr : connected ω 1 e.val.1 (target e.val) :=
      Relation.EqvGen.rel _ _ ⟨e, h, rfl, rfl⟩
    rw [he _ (Finset.mem_sdiff.mp hx).1, he _ (Finset.mem_sdiff.mp hy).1, hq.linked _ _ hr]

theorem Common.edge (h : Common s q) (hs : 0 < s) (e : LatticeBond)
    (hd : e.1 ∈ window b n ∧ target e ∈ window b n)
    (ha : ¬ (e.1 ∈ window b s ∧ target e ∈ window b s)) :
    q e.1 = q (target e) := by
  have hn : e ∉ incidentBonds (box (s-1)) := by
    intro he
    have hmem : neighborhood (box (s-1)) ⊆ box s :=
      (Critical.Activation.neighborhood_box _).trans (Angle.box_le_box (by omega))
    exact ha ⟨Finset.mem_sdiff.mpr ⟨hmem (endpoints_mem he).1, (Finset.mem_sdiff.mp hd.1).2⟩,
      Finset.mem_sdiff.mpr ⟨hmem (endpoints_mem he).2, (Finset.mem_sdiff.mp hd.2).2⟩⟩
  obtain ⟨z, hz⟩ := h
  rw [hz _ (fun hx => hn (mem_incident.mpr (.inl hx))),
    hz _ (fun hy => hn (mem_incident.mpr (.inr hy)))]

theorem Common.weight (h : Common s q) (hs : 0 < s) (hn : s ≤ n)
    (o : ↥(box n)) (a : ↥(box n) → Circle) (r : ↥(box n) → Bool) :
    let J := XY.freeCoupling betaChi (window b n) (box n) -
      XY.freeCoupling betaChi (window b s) (box n)
    graphWeight (first o) (last o) J (flip (lift o q) r a) =
      graphWeight (first o) (last o) J a := by
  intro J
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : J e = 0
  · simp only [he, zero_mul]
  have ha : ¬ (e.val.1 ∈ window b s ∧ target e.val ∈ window b s) := by
    intro h
    have hu := And.intro (window_mono b hn h.1) (window_mono b hn h.2)
    exact he (by simp [J, XY.freeCoupling, h, hu])
  have hd : e.val.1 ∈ window b n ∧ target e.val ∈ window b n :=
    of_not_not fun hd => he (by simp [J, XY.freeCoupling, ha, hd])
  have hl : lift o q (first o e) = lift o q (last o e) := by
    rw [first, last, lift_index o q (Finset.mem_sdiff.mp hd.1).1,
      lift_index o q (Finset.mem_sdiff.mp hd.2).1, h.edge hs e.val hd ha]
  simp only [flip, hl, XY.real_div, re_reflect, im_reflect]
  cases r (lift o q (last o e)) <;> simp [sign]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Inner
end
