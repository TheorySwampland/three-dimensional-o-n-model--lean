module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame

/-! Split the last increment between two contact disks. Each disk
screens the distant observation and all earlier additions outside it.
The disks may overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Set Biarc
open Refined.Cell (Seam rim_union rim_inter)
open Strong.Opening (separate_frame)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

structure Shield (N U Z : Set ℂ) (f : Frame) (p : ℝ × ℝ) (w b : ℝ) : Prop where
  visible : -(3/4:ℝ) ≤ f.base 0
  inside : f.lower p w b ⊆ N
  outside : U ∩ f.disk (2*w) ⊆ f.upper p w b
  distant : Disjoint Z (f.disk (2*w))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {N U Z L V : Set ℂ} {f g : Frame}
    {p r : ℝ × ℝ} {w b : ℝ}

local notation "𝓜" => planeNet G.net

theorem Shield.bound (a : Shield N U Z f p w b)
    (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum x) (hw : 2*w ≤ 1/100)
    (hl : IsOpen L) (hv : IsOpen V) (hs : Seam 𝓜 (frontier L))
    (ha : Apart (𝓜 U) (𝓜 Z)) (hn : N ⊆ L) (hi : L ⊆ V) (hu : V ⊆ U)
    (hd : V \ closure L ⊆ f.disk (2*w)) :
    chargeAt x (𝓜 L) (𝓜 V) (𝓜 Z) ≤ f.fee x 𝓜 p w b := by
  have hm := ha.mono (m.planar.isotone hu) le_rfl
  have hp := m.planar.locality (show Disjoint L (V \ closure L) from
    Set.disjoint_left.mpr fun _ hz hx => hx.2 (subset_closure hz))
  have hb := f.disk_bounded a.visible hw
  rw [gain_join m hl hv hi hs]
  rcases (f.disk (2*w)).eq_empty_or_nonempty with he|he
  · have ht : V \ closure L ⊆ L := hd.trans (by rw [he]; exact empty_subset _)
    have hj : join (𝓜 L) (𝓜 (V \ closure L)) = 𝓜 L :=
      le_antisymm (join_le.mpr ⟨le_rfl,m.planar.isotone ht⟩) (le_join_left ..)
    rw [hj,chargeAt_self]
    exact zero_le
  refine single_sweep v (m.planar.matrix _ (hv.sdiff isClosed_closure) (hb.subset hd))
    hp (hm.mono (m.planar.isotone hi) le_rfl)
    (hm.mono (m.planar.isotone sdiff_subset) le_rfl) ?_
  refine ⟨exterior_matrix m c hΩ (f.disk_open _) hb he,?_,𝓜 (L ∩ f.disk (2*w)),
    m.planar.isotone (subset_inter (a.inside.trans hn) (fun _ h => h.1.1)),
    m.planar.isotone inter_subset_left,
    join_le.mpr ⟨separate_frame m hl (f.disk_open _) (f.disk_rim m hr _),
      (m.planar.locality a.distant).trans (le_join_right ..)⟩,?_⟩
  · rw [Apart,VonNeumannAlgebra.commutant_commutant]
    exact m.planar.isotone inter_subset_left
  exact join_le.mpr ⟨m.planar.isotone ((inter_subset_inter_left _ (hi.trans hu)).trans a.outside),
    m.planar.isotone ((subset_inter (sdiff_subset.trans hu) hd).trans a.outside)⟩

theorem shield_pair (a : Shield N U Z f p w b) (e : Shield N U Z g r w b)
    (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hr : Corner.Rotations G ξ) (v : Vacuum x) (hw : 2*w ≤ 1/100)
    (hn : IsOpen N) (hu : IsOpen U) (hs : Seam 𝓜 (frontier N))
    (ht : Seam 𝓜 (frontier U)) (ha : Apart (𝓜 U) (𝓜 Z)) (hi : N ⊆ U)
    (hd : U \ closure N ⊆ f.disk (2*w) ∪ g.disk (2*w)) :
    chargeAt x (𝓜 N) (𝓜 U) (𝓜 Z) ≤ f.fee x 𝓜 p w b + g.fee x 𝓜 r w b := by
  let V := N ∪ (U ∩ f.disk (2*w))
  have hv : IsOpen V := hn.union (hu.inter (f.disk_open _))
  have hv' : Seam 𝓜 (frontier V) :=
    rim_union m hs (rim_inter m ht (f.disk_rim m hr _))
  have h₁ : N ⊆ V := subset_union_left
  have h₂ : V ⊆ U := union_subset hi inter_subset_left
  refine (chargeAt_subadditive v.unit ha (m.planar.isotone h₁)
    (m.planar.isotone h₂)).trans (add_le_add
      (a.bound m c hΩ hr v hw hn hv hs ha Subset.rfl h₁ h₂ ?_)
      (e.bound m c hΩ hr v hw hv hu hv' ha h₁ h₂ Subset.rfl ?_))
  · intro z hz
    exact (hz.1.resolve_left fun h => hz.2 (subset_closure h)).2
  intro z hz
  exact (hd ⟨hz.1,fun h => hz.2 (closure_mono h₁ h)⟩).resolve_left
    fun h => hz.2 (subset_closure (.inr ⟨hz.1,h⟩))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
