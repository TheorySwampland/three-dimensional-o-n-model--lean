module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit

/-! Distant digits in a finite sample give little information about a
small cube after any planar record. Reduce the distant end to a layer
around a fixed larger cube before taking the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Critical (Spacing Vanishing)
open Equator
open Equator.Loop.Time.Light
open Equator.Plane (sample data block layer place)
open Equator.Prior (flat)
open Equator.Prior.Square (shannon flat_box)
open Equator.Arm.Opening
open Stress.Fixed.Construction.Displacement
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Hole.Reduce (radius radius_tendsto)
open UniqueCFT.Entropy (cmi)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing}

theorem volume_bound (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} (hN : 1 ≤ N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ᶠ r : ℕ in atTop, ∀ᶠ n in atTop, ∀ J P Q : Finset Site,
      Guard.Flat J → J ⊆ box n → P ⊆ move 0 (box (N*r)) →
      Q ⊆ box n → Disjoint Q (move 0 (box (M*r))) →
      Prior.cmi (sample n) J P Q ≤ ε := by
  obtain ⟨M,hM,hm⟩ := Planar.Recovery.Plane.Remote.eventually_cmi hν hN (half_pos hε)
  refine ⟨M,?_⟩
  filter_upwards [hm] with r hr
  let V := move 0 (box (M*r))
  let W := neighborhood V
  filter_upwards [Guard.window_bound hν W (half_pos hε),eventually_subset_box W] with n hn he
  intro J P Q hf hj hp hq hd
  have hp' : P ⊆ V := hp.trans (Guard.Corner.cube_le (Nat.mul_le_mul_right _ hM))
  have h := Prior.Sheet.reduce (Finset.Subset.refl (neighborhood V)) he hj hp' hq hd
  have h₀ := hn (J ∩ W) Finset.inter_subset_right P (hp'.trans (subset_neighborhood V))
    (W \ V) Finset.sdiff_subset
  have h₁ := hr 0 (J ∩ W) P (W \ V) (fun x hx => hf x (Finset.mem_inter.mp hx).1)
    hp Finset.sdiff_disjoint
  exact h.trans (h₀.trans ((add_le_add h₁ le_rfl).trans_eq (add_halves ε)))

theorem digit_cost {n : ℕ} {J P Q : Finset UniqueCFT.Entropy.Sweep.Site}
    (hj : J ⊆ layer n) (hp : P ⊆ layer n) (hq : Q ⊆ layer n)
    (hd : Disjoint J P) (he : Disjoint (J ∪ P) Q) {ε : ℝ}
    (hs : Prior.cmi (sample n) (flat J) (flat P) (flat Q) < ε) :
    ∀ᶠ k in atTop, cmi (shannon (data (sample n))) (block k P) (block k J) (block k Q) ≤ ε := by
  have hall := Finset.union_subset (Finset.union_subset hj hp) hq
  have hl := Prior.Square.information_limit (ν := sample n) hd he
    fun A hA => Prior.Square.sample_fine (flat_box (hA.trans hall))
  filter_upwards [hl.eventually_lt_const hs] with k hk
  simp only [Plane.block_union] at hk
  unfold cmi
  rw [Finset.union_comm (block k P) (block k J)]
  exact (sub_right_comm _ _ _).trans_le hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
