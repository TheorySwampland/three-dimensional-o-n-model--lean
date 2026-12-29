module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Motion

/-! # Sample either band displacement using its four tilted windows -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Plate (Event average)

variable {n L r m p : ℕ} {a : Sweep.Site} {a₀ : ℝ} {M : Marks n} {k : Fin 2} {q : Mark → Bool}

/-- The four-window geometry provides the sample bounds in either displacement
direction. Swapping the transverse axes keeps the same cubic average. -/
theorem Tilted.samples (hf : Tilted M L a r k q)
    (hc : Plate.Budget n (2*m) (markerPeriod L) (markerPeriod L) (markerPeriod L) a₀ m)
    (hw : Plate.Window (markerPeriod L) L r (2*m))
    (hg : Plate.Gaps (2*m) p (2*m) r r fraction) (hL : 0 < L) (E : Mark → Event n)
    (ht : ∀ i, |(E i).time-(if i.1.2.2 = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1)| ≤ 2*(r:ℤ))
    (hr : ∀ i, (E i).probe.region = (M.probe i.2).region)
    (hx : ∀ i z, (E i).pose.atSite z k = markerCoordinate L (axis k i) (z k+a k))
    (hi : ∀ i, Set.InjOn ((E i).pose.reduce (markerPeriod L) (markerPeriod L)) ↑(E i).probe.region)
    (hd : ∀ i j, i ≠ j → ((E i).time : ZMod (markerPeriod L).val) = (E j).time →
      Disjoint ((E i).probe.region.image ((E i).pose.reduce (markerPeriod L) (markerPeriod L)))
        ((E j).probe.region.image ((E j).pose.reduce (markerPeriod L) (markerPeriod L))))
    (hi' : ∀ i, Set.InjOn ((E i).swap.pose.reduce (markerPeriod L) (markerPeriod L)) ↑(E i).swap.probe.region)
    (hd' : ∀ i j, i ≠ j → ((E i).swap.time : ZMod (markerPeriod L).val) = (E j).swap.time →
      Disjoint ((E i).swap.probe.region.image ((E i).swap.pose.reduce (markerPeriod L) (markerPeriod L)))
        ((E j).swap.probe.region.image ((E j).swap.pose.reduce (markerPeriod L) (markerPeriod L)))) :
    Samples (2*m) (Real.exp m) fraction (fun j : ℤ =>
      average (markerPeriod L) (markerPeriod L) (markerPeriod L) Finset.univ (slide k E q (p*j))) := by
  let T := markerPeriod L
  obtain ⟨f,c,hselected,h₀,h₁,h₂,h₃,hplace⟩ := hf
  have hpiece : Plate.piece f 0 = Finset.univ.filter fun i => q i := by
    ext i
    simp [hselected i]
  have hhalf : (T.val/2:ℕ) = 4*L := by
    change (markerPeriod L).val/2 = _
    rw [markerPeriod_val hL]
    omega
  have hfour (A : Mark → Event n) (hAt : ∀ i, (A i).time = (E i).time)
      (hAr : ∀ i, (A i).probe.region = (E i).probe.region)
      (hAx : ∀ i z, (A i).pose.atSite z 0 = markerCoordinate L (axis k i) (z k+a k))
      (hAi : ∀ i, Set.InjOn ((A i).pose.reduce T T) ↑(A i).probe.region)
      (hAd : ∀ i j, i ≠ j → ((A i).time : ZMod T.val) = (A j).time →
        Disjoint ((A i).probe.region.image ((A i).pose.reduce T T))
          ((A j).probe.region.image ((A j).pose.reduce T T))) :
      Samples (2*m) (Real.exp m) fraction
        (fun j : ℤ => average T T T Finset.univ (Plate.east A (Plate.piece f 0) (p*j))) := by
    refine hc.four (τ := 2*(L:ℤ)-1) hg hw A f c h₀ h₁ h₂ h₃ ?_ ?_ hAi hAd
    · intro i
      have h := ht i
      by_cases ht₀ : i.1.2.2 = 0
      · refine ⟨false, ?_⟩
        simpa only [hAt, ht₀, ite_true, Bool.false_eq_true, ite_false, add_zero] using h
      · refine ⟨true, ?_⟩
        have hτ : (2*(L:ℤ)-1)+(((markerPeriod L).val/2:ℕ):ℤ) = 6*(L:ℤ)-1 := by
          have he : (markerPeriod L).val/2 = 4*L := hhalf
          rw [he]
          omega
        simpa only [hAt, ht₀, ite_false, ite_true, hτ] using h
    · intro i
      obtain ⟨v, hv⟩ := hplace i
      refine ⟨v, fun z hz => ?_⟩
      rw [hAr, hr] at hz
      have h := hv z hz (E i).time (ht i)
      simpa only [hAt, hAx] using h
  have hcases : k = 0 ∨ k = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) k
  rcases hcases with rfl | rfl
  · have hs := hfour E (fun _ => rfl) (fun _ => rfl) hx hi hd
    simpa only [hpiece, slide, ite_true] using hs
  · have hAx (i : Mark) (z : Sweep.Site) :
        (E i).swap.pose.atSite z 0 = markerCoordinate L (axis 1 i) (z 1+a 1) := by
      change (E i).pose.swap.atSite z 0 = _
      rw [Plate.Pose.atSite_swap, Equiv.swap_apply_left]
      exact hx i z
    have hs := hfour (fun i => (E i).swap) (fun _ => rfl) (fun _ => rfl) hAx hi' hd'
    have hEq :
        (fun j : ℤ => average T T T Finset.univ (slide 1 E q (p*j))) =
        fun j : ℤ => average T T T Finset.univ
          (Plate.east (fun i => (E i).swap) (Plate.piece f 0) (p*j)) := by
      funext j
      rw [slide, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ← hpiece, Plate.average_swap, Plate.north_swap]
    rw [hEq]
    exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
