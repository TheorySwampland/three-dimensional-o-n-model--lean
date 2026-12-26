module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Pack
public import ONModel3D.StatisticalMechanics.Susceptibility.Cycle.Limit
public import ONModel3D.StatisticalMechanics.Susceptibility.Seed.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Tile.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Shape.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Result

/-! The chessboard bound and its uniform pressure and energy consequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure

open MeasureTheory Filter PhaseDiagram
open FixedCenter.Large (prismMap twist uniform action)
open FixedCenter.Large.Charge (plane layerKernel level cycle sectionLevel)
open Stiffness.Slab (Plate fieldPotential)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h t : ℝ} {M n : ℕ}

open FixedCenter.Large
open Stiffness.Slab (act act_eq_energy)
open LeeYang (prior projection)
variable {k r : ℕ}

theorem tile (hN : 2 ≤ N.val) (hij : i ≠ j) {B : ℝ} (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {β : ℝ}, β ∈ divergenceSet N → β ≤ B → Tile (gain β hij 0) D := by
  obtain ⟨C,hC,hp⟩ := Seed.exists_piece hN hij hB
  obtain ⟨D,hD,ht⟩ := Susceptibility.Tile.of_cube hC
  refine ⟨D,hD,?_⟩
  intro β hd hβ
  refine ht (gain β hij 0) (cubeGain β i j) (fun h hh t =>
    ⟨_,Cycle.tendsto hd.1.le hij h t,Cycle.field_le hd.1.le hij hh.le t⟩) ?_
  intro r h hh t
  filter_upwards [eventually_ge_atTop r, hp hd hβ r] with k hr hk
  obtain ⟨P,hi,he⟩ := hk
  refine ⟨hr,cube_pack hd.1.le hij hh t hr P hi (by positivity) ?_⟩
  exact (div_le_iff₀' (by positivity)).mpr he

theorem compact_interval {K : Set ℝ} (hc : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ K ⊆ Set.Icc b B := by
  rcases K.eq_empty_or_nonempty with he | hn
  · exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [he]⟩
  obtain ⟨b,hb⟩ := hc.exists_isLeast hn
  obtain ⟨B,hB⟩ := hc.exists_isGreatest hn
  exact ⟨b,B,hp hb.1,hp hB.1,fun _ hx => ⟨hb.2 hx,hB.2 hx⟩⟩

/-- One common pressure function and one common conjugate give both estimates. -/
theorem estimates (hN : 2 ≤ N.val) (hij : i ≠ j) {K : Set ℝ}
    (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ c C r D : ℝ, 0 < c ∧ 0 < C ∧ r ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < D ∧
      ∀ β ∈ K ∩ divergenceSet N,
      let g := gain β hij 0
      let e := dual g
      IsPressurePair β i j g e ∧ DyadicBound g e D ∧
      (∀ μ : ℝ, |μ| ∈ Set.Ioo (0:ℝ) r →
        c * |μ|^3 / Real.log (1/|μ|)^2 ≤ g μ) ∧
      (∀ v : ℝ, |v| ∈ Set.Ioo (0:ℝ) r →
        e v ≤ C * |v|^(3/2:ℝ) * Real.log (1/|v|)) := by
  obtain ⟨b,B,hb,hB,hK'⟩ := compact_interval hK hp
  obtain ⟨A,hA,ha⟩ := Susceptibility.Shape.bound hij hb hB
  obtain ⟨T,hT,ht⟩ := tile hN hij hB
  obtain ⟨c,C,r,D,hc,hC,hr,hD,hu⟩ := Dual.uniform hB hA hT
  refine ⟨c,C,r,D,hc,hC,hr,hD,?_⟩
  intro β hβ
  have hi := hK' hβ.1
  obtain ⟨he,hs,hl,hf⟩ := ha β hi
  exact ⟨he,hu _ hs hl (ht hβ.2 hi.2) hf⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Pressure
end
