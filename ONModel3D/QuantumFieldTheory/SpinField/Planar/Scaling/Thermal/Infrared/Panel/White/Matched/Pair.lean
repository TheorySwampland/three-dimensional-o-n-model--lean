module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Eighth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Box
import Mathlib.Tactic.Linarith

/-! An exterior spin record separates two calibrated cubes.
Use the single-site estimate after pinning their common exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open Scaling.Equator Window.Bridge Window.Bridge.High
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont observedSites mem_observedSites)
open Channel (coord_bound)

variable {p A : ℝ}

theorem pair (ht : Current.BoundedTwist) (hp : 3/2 < p) (hp' : p ≤ 2) (hA : 0 < A) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ (β : ℝ) (hβ : β ∈ Set.Icc (betaChi/2) betaChi), ∀ R : ℕ,
      (∀ r ≤ R, NonGaussian.Charge.Regular (boxSum (XY.freeState β)) p A r) →
      ∀ {Λ : Finset Site} {ι : Type} [Fintype ι] {E : ℝ}
        (Y : Channel ↥Λ ι) (S : Finset ↥Λ) (i j : Fin 2) (x y : ↥Λ)
        (_hx : move x.val (box (R+1)) ⊆ Λ) (_hy : move y.val (box (R+1)) ⊆ Λ)
        (_hs : ∀ z ∈ S, z.val ∉ move x.val (box R) ∧ z.val ∉ move y.val (box R))
        (_hd : 2*(R:ℝ)+1 < dist x.val y.val)
        (_hA : ∀ k, 0 ≤ Y.amp k)
        (_he : ∀ i, Y.price i ≤ E / boxSum (XY.freeState β) R),
        Y.moment (freeGraph (Length.in_band hβ).1.le Λ) S i j x y 8 ≤
          256 * (4*C*C*shrink 16 C ((3-p)/2) (E*D^2) * (D*Window.Prediction.magnetic (XY.freeState β) R))^16 := by
  obtain ⟨D,C,hD,hC,hh⟩ := bound ht hp hp' hA
  refine ⟨D,C,hD,hC,fun β hβ R hr Λ ι _ E Y S i j x y hx hy hs hd ha he => ?_⟩
  let X := move x.val (box R)
  let Z := move y.val (box R)
  let L := outside Λ X Z
  let g := freeGraph (Length.in_band hβ).1.le Λ
  let U := 4*C*C*shrink 16 C ((3-p)/2) (E*D^2) *
    (D*Window.Prediction.magnetic (XY.freeState β) R)
  have hm {z : ↥Λ} (hz : move z.val (box (R+1)) ⊆ Λ)
      (hn : ∀ k ∈ L, k.val ∉ move z.val (box R)) (a : Fin 2) :
      Y.estimate g L (coord a z) 16 ≤ (U^8)^2 := by
    rw [← pow_mul]
    exact Y.estimate_bound g L (by decide : Even 16) (coord_cont a z) (coord_bound a z)
      (fun ξ => hh β hβ R hr Y L ξ hz hn ha he a)
  have ht : S ⊆ L := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs z hz⟩
  have hd' : (R:ℝ) + 1 + R < dist x.val y.val := by linarith only [hd]
  have hc : Split g L (observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hd' hu hv)
  have h₁ : x ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have h₂ : y ∉ observedSites Λ X := by
    intro h
    exact (apart hd' ((mem_observedSites ..).mp h) (center_mem ..)).not_ge
      (by rw [dist_self]; exact zero_le_one)
  have hu := hm hx (fun _ hz => (Finset.mem_filter.mp hz).2.1) i
  have hv := hm hy (fun _ hz => (Finset.mem_filter.mp hz).2.2) j
  refine (Y.two_roots g S ht hc h₁ h₂ (by positivity) (by positivity) hu hv).trans_eq ?_
  rw [← pow_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Matched
