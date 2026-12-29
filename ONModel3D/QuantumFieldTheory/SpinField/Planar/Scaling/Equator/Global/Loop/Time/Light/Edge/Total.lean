module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Conjugate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! # Eventual digit support and local operations in a fixed row -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter
open Equator.Plane (Bit block_disjoint mem_block)

variable {W : Ultrafilter (ℕ × ℕ)}

theorem eventually_row (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ) :
    Tendsto (fun q : ℕ × ℕ => (i, q)) W (mesh (pure i)) := by
  intro s hs
  exact Eventually.filter_mono hW (eventually_curry_iff.mpr (eventually_pure.mp (eventually_mesh.mp hs)))

theorem digits_row (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) :
    Tendsto (fun q : ℕ × ℕ => q.2) W atTop := by
  refine tendsto_atTop.mpr fun d => Eventually.filter_mono hW (eventually_curry_iff.mpr ?_)
  exact .of_forall fun _ => eventually_ge_atTop d

theorem avoid (s : Finset Bit) : ∀ᶠ d : ℕ in atTop, ∀ i ∈ s, i.2 < d :=
  (eventually_all_finset s).mpr fun i _ => eventually_gt_atTop i.2

theorem eventually_bits (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (s : Finset Bit)
    (i : ℕ) : ∀ᶠ q : ℕ × ℕ in W, s ⊆ Patch.total (i, q) := by
  apply Eventually.filter_mono hW
  apply eventually_curry_iff.mpr
  filter_upwards [Equator.Plane.Limit.eventually_layer (s.image Prod.fst)] with n hn
  filter_upwards [avoid s] with d hd j hj
  exact mem_block.mpr ⟨hn (Finset.mem_image_of_mem Prod.fst hj), hd j hj⟩

variable {X Y : Ultra.operators Wave.Layer} {i : ℕ}
  {B C : Finset UniqueCFT.Entropy.Sweep.Site}

theorem rowOn_dagger (hX : Plane.rowOn W X i B) :
    Plane.rowOn W (Recover.dagger X) i B := by
  filter_upwards [hX] with q hq
  obtain ⟨hs, M, hM⟩ := hq
  refine ⟨hs, star M, ?_⟩
  change star (X.val (i, q)) = _
  rw [hM, Recover.star_onRegion]

theorem rowOn_commute (hX : Plane.rowOn W X i B) (hY : Plane.rowOn W Y i C)
    (hd : Disjoint B C) : ∀ᶠ q : ℕ × ℕ in W, Commute (X.val (i, q)) (Y.val (i, q)) := by
  filter_upwards [hX, hY] with q hx hy
  obtain ⟨hs, M, hM⟩ := hx
  obtain ⟨ht, N, hN⟩ := hy
  rw [hM, hN]
  exact Wave.disjoint_commute (block_disjoint q.2 hd) hs ht M N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
