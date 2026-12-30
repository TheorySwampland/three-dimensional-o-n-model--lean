module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Change.Window

/-! Another cell as the origin. The local comparison at a cell does not
depend on the choice of the origin, only on the set of cells around it
and on their letters. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (tile region ball center width localGap mark pinsets)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem center_shift (c : Site) (L : ℕ) (u i : Site) :
    center (center c L u) L i = center c L (u+i) := by
  unfold center
  rw [smul_add,add_assoc]

theorem tile_shift (c : Site) (L : ℕ) (u i : Site) :
    tile (center c L u) L i = tile c L (u+i) := by
  unfold tile
  rw [center_shift]

theorem ball_shift (c : Site) (L : ℕ) (u i : Site) (m : ℕ) :
    ball (center c L u) L i m = ball c L (u+i) m := by
  unfold ball
  rw [center_shift]

theorem region_shift (c : Site) (L : ℕ) (u : Site) (V : Finset Site) :
    region (center c L u) L V = region c L (move u V) := by
  ext x
  unfold region
  rw [Finset.mem_biUnion,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    exact ⟨u+i,(mem_move u i).mpr hi,tile_shift c L u i ▸ hx⟩
  · rintro ⟨w,hw,hx⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hw
    exact ⟨i,hi,(tile_shift c L u i).symm ▸ hx⟩

private def gapOf {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) (D T E : Finset Site) (z : Site) (m : ℕ)
    (σ : Ω) : ℝ :=
  have : Nonempty Ω := ⟨exterior 0⟩
  tvDist ((Posterior.conditioned S hS y (D \ E) σ).toMeasure.map (LayerBridge.Exterior.read T))
    ((FixedCenter.Five.Heat.post (ProbabilityTheory.condDistrib id (LayerBridge.Exterior.read E)
      (Block.law z m).toMeasure (LayerBridge.Exterior.read E σ)) (Posterior.table S) 1 y).map
        (LayerBridge.Exterior.read T))

private theorem localGap_congr {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) {c c' v v' : Site} {L : ℕ} {J J' : Finset Site}
    (h₁ : center c L v = center c' L v') (h₂ : region c L J = region c' L J') :
    localGap c L S hS y v J = localGap c' L S hS y v' J' := by
  have hb : ball c L v 3 = ball c' L v' 3 := by unfold ball; rw [h₁]
  have ht : tile c L v = tile c' L v' := by unfold tile; rw [h₁]
  funext σ
  change gapOf S hS y (ball c L v 3) (tile c L v) (region c L J) (center c L v) (5 * width L) σ =
    gapOf S hS y (ball c' L v' 3) (tile c' L v') (region c' L J') (center c' L v') (5 * width L) σ
  rw [hb,ht,h₁,h₂]

private theorem move_add (u v : Site) (V : Finset Site) : move u (move v V) = move (u+v) V := by
  unfold move
  rw [Finset.map_map]
  exact congrArg (fun f => Finset.map f V) (Function.Embedding.ext fun x => (add_assoc u v x).symm)

private theorem pinsets_shift (u i : Site) :
    pinsets (u+i) = (pinsets i).image (move u) := by
  ext J
  rw [Finset.mem_image,Block.mem_pinsets]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨move (-u) J,Block.mem_pinsets.mpr ⟨?_,fun h => h₂ ?_⟩,?_⟩
    · have := Finset.map_subset_map (f := (Equiv.addLeft (-u)).toEmbedding) |>.mpr h₁
      refine this.trans_eq ?_
      change move (-u) (move (u+i) (box 3)) = _
      rw [move_add,neg_add_cancel_left]
    · have := (mem_move (-u) (u+i) (Λ := J)).mp (by rwa [neg_add_cancel_left])
      exact this
    · rw [move_add,add_neg_cancel]
      ext x
      simpa only [zero_add] using mem_move (Λ := J) 0 x
  · rintro ⟨K,hK,rfl⟩
    obtain ⟨h₁,h₂⟩ := Block.mem_pinsets.mp hK
    refine ⟨?_,fun h => h₂ ((mem_move u i).mp h)⟩
    rw [← move_add]
    exact Finset.map_subset_map.mpr h₁

theorem mark_shift {I : Type} [Fintype I] (S : I × Fin 2 → Observable)
    (hS : ∀ i, Measurable (S i)) (y : I × Fin 2 → ℝ) (c : Site) (L : ℕ) (u i : Site) :
    mark (center c L u) L S hS y i = mark c L S hS y (u+i) := by
  funext σ
  unfold mark
  have hi : Set.InjOn (move u) (pinsets i) := fun J _ K _ h => Finset.map_injective _ h
  rw [pinsets_shift,Finset.sum_image hi]
  congr 2
  exact Finset.sum_congr rfl fun J _ => congrFun
    (localGap_congr S hS y (center_shift c L u i) (region_shift c L u J)) σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
