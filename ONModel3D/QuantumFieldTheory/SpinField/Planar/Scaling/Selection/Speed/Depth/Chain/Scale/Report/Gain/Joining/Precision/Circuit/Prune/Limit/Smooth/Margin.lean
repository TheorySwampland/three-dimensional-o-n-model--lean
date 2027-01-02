module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Window.Fold
import Mathlib.Tactic.Linarith

/-! Each moving point stays away from the other moving points and the
compact external windows in the spherical chord distance. No separation
between external windows is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth

open Filter Set
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block)
open Chain.Scale.Report.Gain.Joining.Spherical
open Pressure.Hard (chord chord_pos)
open scoped Topology Classical

variable {n : ℕ} {b : Block} {x : Config 2 n} {d : ℝ}

structure Margin (b : Block) (x : Config 2 n) (d : ℝ) : Prop where
  positive : 0 < d
  small : d ≤ 1
  inner : ∀ i j, i ≠ j → d ≤ chord (x i) (x j)
  outer : ∀ i j y, y ∈ tsupport ⇑(b.f j) → d ≤ chord (x i) y

theorem Margin.injective (h : Margin b x d) : Function.Injective x := by
  intro i j he
  by_contra hij
  have hp := h.positive.trans_le (h.inner i j hij)
  rw [he,chord,dist_self] at hp
  exact lt_irrefl _ hp

theorem Margin.append (h : Margin b x d) {y : Config 2 b.n} (hy : Function.Injective y)
    (hs : ∀ i, y i ∈ tsupport ⇑(b.f i)) :
    Function.Injective (Fin.append x y) := by
  refine Fin.append_injective_iff.mpr ⟨h.injective,hy,?_⟩
  intro i j he
  have hp := h.positive.trans_le (h.outer i j _ (hs j))
  rw [he,chord,dist_self] at hp
  exact lt_irrefl _ hp

private theorem compact_chord {S : Set (Point 2)} {p : Point 2}
    (hs : IsCompact S) (hp : p ∉ S) : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ y ∈ S, 3*d ≤ chord p y := by
  by_cases hn : S.Nonempty
  · obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn hn
      (show Continuous (chord p) from continuous_const.dist Atlas.embed_continuous).continuousOn
    have ht := div_pos (chord_pos (show p ≠ z from fun he => hp (he.symm ▸ hz))) zero_lt_three
    filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with d hd y hy
    exact le_trans (by linarith only [hd] : 3*d ≤ chord p z) (hm hy)
  exact .of_forall fun _ y hy => (hn ⟨y,hy⟩).elim

theorem margin (hb : b.compact) (hi : Function.Injective x)
    (hd : ∀ i j, x i ∉ tsupport ⇑(b.f j)) :
    ∃ d : ℝ, ∀ᶠ z in 𝓝 x, Margin b z d := by
  have hu : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → 3*d ≤ chord (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ hn => (hn h).elim
    have ht := div_pos (chord_pos (hi.ne h)) zero_lt_three
    filter_upwards [(eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with d he _
    linarith only [he]
  have hv : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ i j, ∀ y ∈ tsupport ⇑(b.f j), 3*d ≤ chord (x i) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => compact_chord (hb j) (hd i j)
  have hd₀ : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,h₀,h₁,h₂,h₃⟩ := (hd₀.and
    (((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and (hu.and hv))).exists
  have ht : ∀ᶠ z in 𝓝 x, ∀ i, dist (Atlas.embed (z i)) (Atlas.embed (x i)) < d :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp
      ((Atlas.embed_continuous.comp (continuous_apply i)).tendsto x) d h₀
  refine ⟨d,ht.mono fun z hz => ⟨h₀,h₁.le,?_,?_⟩⟩
  · intro i j hij
    have h := h₂ i j hij
    unfold chord at h ⊢
    have ha := dist_triangle (Atlas.embed (x i)) (Atlas.embed (z i)) (Atlas.embed (x j))
    rw [dist_comm (Atlas.embed (x i)) (Atlas.embed (z i))] at ha
    linarith only [h,hz i,hz j,ha,
      dist_triangle (Atlas.embed (z i)) (Atlas.embed (z j)) (Atlas.embed (x j))]
  intro i j y hy
  have h := h₃ i j y hy
  unfold chord at h ⊢
  have ha := dist_triangle (Atlas.embed (x i)) (Atlas.embed (z i)) (Atlas.embed y)
  rw [dist_comm (Atlas.embed (x i)) (Atlas.embed (z i))] at ha
  linarith only [h,hz i,ha,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer.Smooth
end
