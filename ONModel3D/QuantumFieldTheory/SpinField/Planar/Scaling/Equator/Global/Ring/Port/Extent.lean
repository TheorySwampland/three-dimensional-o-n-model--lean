module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Port.Cap

/-! Transfer the geometric separation of the two retained parts to the
finite lattice. The exterior may include the entire rest of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt

open Set Bornology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Rim

variable {ι : Type} {q s R : ℝ} {A C T : Set ℂ}
    (b : Belt ι q s R A C T) (ω : Circle × ℂ)

theorem w_le (hc : Sweep.Window C) : sites ω b.W ⊆ sites ω C :=
  sites_mono hc.bounded b.hW ω

theorem k_le (hc : Sweep.Window C) : sites ω b.K ⊆ sites ω C \ sites ω b.W := by
  rw [← sites_sdiff hc.bounded (hc.bounded.subset b.hW)]
  exact sites_mono (hc.bounded.subset sdiff_subset) b.hK ω

theorem bound_w (hc : Sweep.Window C) :
    ∀ i ∈ sites ω b.W, ‖position ω i-b.o‖ ≤ 100*R :=
  fun _ hi => b.extent _ (Or.inr ((mem_sites (hc.bounded.subset b.hW)).mp hi))

theorem bound_ak (ha : Sweep.Window A) (hc : Sweep.Window C) :
    ∀ i ∈ sites ω A ∪ sites ω b.K, ‖position ω i-b.o‖ ≤ 100*R := by
  have hk := hc.bounded.subset (b.hK.trans sdiff_subset)
  rw [← sites_union ha.bounded hk]
  exact fun _ hi => b.extent _ (Or.inl ((mem_sites (ha.bounded.union hk)).mp hi))

theorem distance (ha : Sweep.Window A) (hc : Sweep.Window C) (n : ℕ) :
    ∀ i ∈ sites ω A ∪ sites ω b.K,
      ∀ j ∈ remote ω T n ∪ ((sites ω C \ sites ω b.W) \ sites ω b.K),
      gap q s/1000 ≤ ‖position ω i-position ω j‖ := by
  have hk := hc.bounded.subset (b.hK.trans sdiff_subset)
  have hw := hc.bounded.subset b.hW
  have hd : IsBounded (C \ b.W) := hc.bounded.subset sdiff_subset
  rw [← sites_union ha.bounded hk, ← sites_sdiff hc.bounded hw, ← sites_sdiff hd hk]
  intro i hi j hj
  exact b.split _ ((mem_sites (ha.bounded.union hk)).mp hi) _
    ((Finset.mem_union.mp hj).imp (fun h => ((mem_remote ω).mp h).2)
      (mem_sites (hd.subset sdiff_subset)).mp)

include b in
theorem off_a (ha : Sweep.Window A) (n : ℕ) : Disjoint (sites ω A) (remote ω T n) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp b.hAT ((mem_sites ha.bounded).mp hi) ((mem_remote ω).mp hj).2

include b in
theorem off_c (hc : Sweep.Window C) (n : ℕ) : Disjoint (remote ω T n) (sites ω C) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp b.hTC ((mem_remote ω).mp hi).2 ((mem_sites hc.bounded).mp hj)

theorem remote_le (T : Set ℂ) (n : ℕ) : remote ω T n ⊆ Plane.layer n :=
  fun _ hi => ((mem_remote ω).mp hi).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Belt
end
