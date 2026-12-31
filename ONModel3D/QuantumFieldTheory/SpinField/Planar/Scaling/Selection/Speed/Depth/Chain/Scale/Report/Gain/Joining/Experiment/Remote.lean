module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Plane

/-! The exterior of a translated window may contain distant cells in
other charts. Separate them using their raw supports before projecting. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (index tile center width)
open Recovery.Layer.Band.Tree (extent tile_combine combine_assoc index_iff)
open Seed.Extract (Plane place outside reverse)
open StatisticalMechanics

variable {N : ℕ} {u : Site} {S : Pins R}

theorem inside {w : Site}
    (hi : index 0 ℓ (-(Block.center 0 ℓ (width m • u)) + w) ∈ box (combine N m)) :
    ∃ j : ↥(box N), w ∈ tile 0 (combine m ℓ) (u+j.val) := by
  let c := Block.center 0 (combine m ℓ) u
  have h₀ : Block.center 0 ℓ (width m • u) = c := by
    simp only [c,Block.center,Recovery.Layer.Band.Tree.width_combine,mul_smul]
  have ha := index_iff.mp hi
  rw [combine_assoc,h₀] at ha
  have hc : w ∈ Block.ball 0 (combine m ℓ) u N := by
    have hm := (mem_move c _).mpr ha
    rw [add_neg_cancel_left] at hm
    exact hm
  rw [Block.mem_ball] at hc
  have hd : index 0 (combine m ℓ) w - u ∈ box N := by
    rw [← mem_move u,add_sub_cancel]
    exact hc
  exact ⟨⟨_,hd⟩,Block.mem_tile.mpr (add_sub_cancel _ _).symm⟩

private theorem outside_ne {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {e : I ↪ J} {x : J}
    (hx : x ∈ outside e) (i : I) : e i ≠ x :=
  fun he => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,he⟩)

theorem Extends.remote (h : Extends L R k) (hl : R.Separate)
    (h₁ : S.Separated) (h₂ : S.Reads v)
    (hc : ∀ σ, Extends.Agrees L k H r v (read L.region σ) (read R.region σ))
    (hr : ∀ j ∈ box N, u+j ∈ L.leaf)
    (ht : ∀ j : ↥(box N), tile 0 (combine m ℓ) (u+j.val) ⊆ S.patch (k+1) (u+j.val))
    (x : ↥L.leaf) (hx : x ∈ outside (place hr)) (d : ↥(box m))
    (σ τ : SpinConfiguration 2)
    (he : ∀ w, index 0 ℓ w ∉ box (combine N m) → σ w = τ w) :
    r.sensor x d (read L.region (reverse m ℓ u σ)) =
      r.sensor x d (read L.region (reverse m ℓ u τ)) := by
  rw [← hc _ x d,← hc _ x d]
  have hs (z : ↥L.leaf) : (k+1,z.val) ∈ R.nodes :=
    h.node 0 z.val ((L.base _).mpr z.property)
  refine h₂.same _ (R.closed k _ (hs x) d) (fun w hw => ?_)
  refine he (-(Block.center 0 ℓ (width m • u)) + w) ?_
  intro hi
  obtain ⟨j,hj⟩ := inside (u := u) (m := m) hi
  have hw' : w ∈ S.patch (k+1) x.val := by
    rw [Pins.patch]
    exact mem_biUnion.mpr ⟨d,mem_univ _,hw⟩
  exact outside_ne hx j (Subtype.ext (h₁.unique hl (hs (place hr j)) (hs x) (ht j hj) hw'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
