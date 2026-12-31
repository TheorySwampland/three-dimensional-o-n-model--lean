module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame

/-! A single comparison moves all conditioning outside the small frame to its exterior observer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote

open Set Metric Filter Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam rim_inter)
open Strong.Opening (separate_frame)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x : H}
    {D E F L U W K V : Set ℂ} {Y : VonNeumannAlgebra H} {q : ℝ}
    {f k : Frame} {C A a b h h₀ r s t l T u v : ℝ} {p : ℂ}

local notation "𝓜" => planeNet G.net

theorem sweep (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Vacuum x) (hl : IsOpen L) (hu : IsOpen U) (hi : L ⊆ U)
    (hs : Seam 𝓜 (frontier L)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hr : Seam 𝓜 (frontier D)) (ha : Apart (𝓜 U) Y) (hy : Apart Y (𝓜 D))
    (hd : U \ closure L ⊆ D) :
    chargeAt x (𝓜 L) (𝓜 U) Y ≤
      chargeAt x (𝓜 (D ∩ L)) (𝓜 (D ∩ U)) (𝓜 D).commutant := by
  have hp := m.planar.locality (show Disjoint L (U \ closure L) from
    disjoint_left.mpr fun _ hz hx => hx.2 (subset_closure hz))
  rw [gain_join m hl hu hi hs]
  rcases D.eq_empty_or_nonempty with he|he
  · have ht : U \ closure L ⊆ L := hd.trans (by rw [he]; exact empty_subset _)
    have hj : join (𝓜 L) (𝓜 (U \ closure L)) = 𝓜 L :=
      le_antisymm (join_le.mpr ⟨le_rfl,m.planar.isotone ht⟩) (le_join_left ..)
    rw [hj,chargeAt_self]
    exact zero_le
  refine Tip.single_sweep hx (m.planar.matrix _ (hu.sdiff isClosed_closure) (hb.subset hd))
    hp (ha.mono (m.planar.isotone hi) le_rfl)
    (ha.mono (m.planar.isotone sdiff_subset) le_rfl) ?_
  refine ⟨exterior_matrix m c hΩ ho hb he,?_,𝓜 (D ∩ L),
    le_rfl,m.planar.isotone inter_subset_right,?_,?_⟩
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone inter_subset_left
  · rw [inter_comm]
    exact join_le.mpr ⟨separate_frame m hl ho hr,hy.trans (le_join_right ..)⟩
  exact join_le.mpr ⟨m.planar.isotone (inter_subset_inter_right _ hi),
    m.planar.isotone (subset_inter hd sdiff_subset)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote
end
