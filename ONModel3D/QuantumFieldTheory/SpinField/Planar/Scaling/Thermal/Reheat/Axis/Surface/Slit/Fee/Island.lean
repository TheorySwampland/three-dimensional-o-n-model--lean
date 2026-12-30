module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Island
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Reduce the curved record to a bounded guard, then use the same
moment estimate as for the straight column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Arm.Opening.Guard (thick thick_subset thick_box thick_far mem_thick spot
  spot_place spot_le bounded mem_box lift flat_mem flat_box flat_flat place_box)
open Equator.Loop.Time.Lower.Slit (Curve Column column_norm)
open Guard (Eventual window_bound)
open scoped Classical

private theorem classical (f : Curve) (h : Complete f) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) : ∃ w : ℝ, 0 < w ∧ w ≤ 1/2 ∧ Eventual fun β r =>
      ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
        M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, position ω i ∈ Column f w r) →
        (∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
          Equator.Prior.cmi (sample β n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) ≤ ε := by
  obtain ⟨w,hw,d,hd,h⟩ := h (s/8) (ε/2) (by positivity) (by positivity)
  refine ⟨min w (1/2),lt_min hw (by norm_num),min_le_right ..,d,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r hr h₀ β hb
  specialize hr β hb
  intro ω hω
  let m := ⌈3*r + 2 + s/4*r + 1⌉₊
  have hm : 3*r + 2 + s/4*r + 1 ≤ m := Nat.le_ceil _
  filter_upwards [window_bound β (box m) (half_pos hε),eventually_subset_box (box m)] with n hn hb
  intro M X hM hX hc hd
  have hx : X ⊆ layer n := hX.trans Finset.sdiff_subset
  have hsr : 0 < s*r := by positivity
  have hp : ∀ x ∈ flat X, ‖x‖ ≤ 3*r + 2 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    exact bounded hω rfl (by rw [spot_place]; exact column_norm f h₀.le (min_le_right ..) (hc i hi))
  have hq : 0 ≤ s/4*r := by positivity
  have hP : flat X ⊆ box m := fun x hx => mem_box.mpr (by linarith only [hp x hx,hm,hq])
  have hN := thick_box (d := s/4*r) hp hm
  have hV := thick_subset hq hP
  set V := thick m (flat X) (s/4*r) with hv
  have near {i j : Sweep.Site} (hi : i ∈ layer n) (hj : j ∈ X) (hij : ‖place i - place j‖ ≤ s/4*r) :
      i ∈ M ∪ X := by
    refine hd i hi j hj ?_
    have h₂ := spot_le ω (place i) (place j)
    rw [spot_place,spot_place] at h₂
    linarith only [h₂,hij,hsr]
  have hdis : Disjoint (flat (layer n \ (M ∪ X))) V := Finset.disjoint_left.mpr fun x hx hx' => by
    obtain ⟨_,y,hy,hxy⟩ := mem_thick.mp hx'
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hy
    obtain ⟨hi,hi'⟩ := Finset.mem_sdiff.mp hi
    exact hi' (near hi hj hxy)
  refine (Sheet.reduce β (Finset.Subset.refl _) (hN.trans hb) (flat_box hM) hV
    (flat_box Finset.sdiff_subset) hdis).trans ?_
  refine (hn _ (Finset.inter_subset_right.trans hN) _ hP _ (Finset.sdiff_subset.trans hN)).trans ?_
  have hs' : s/8*r ≤ s/4*r := mul_le_mul_of_nonneg_right (by linarith only [hs]) h₀.le
  have column : ∀ x ∈ flat X, spot ω x ∈ Column f w r := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := flat_mem.mp hx
    rw [spot_place]
    exact ⟨(hc i hi).1.trans (mul_le_mul_of_nonneg_right (min_le_left ..) h₀.le),(hc i hi).2⟩
  have hh := hr ω hω (flat M ∩ neighborhood V) (flat X) (neighborhood V \ V)
    (fun x hx => flat_flat _ x (Finset.mem_inter.mp hx).1) (flat_flat _) column
    (fun x hx y hy hxy => ?_) fun x hx y hy => ?_
  · linarith only [hh]
  · have hb' : x ∈ box m := mem_box.mpr (by linarith only [hp y hy,norm_sub_norm_le x y,hxy,hs',hm])
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hy
    have hl := lift hx
    have hi : ![x 1,x 2] ∈ layer n := place_box.mp (by rw [hl]; exact hb hb')
    rcases Finset.mem_union.mp (near hi hj (by rw [hl]; exact hxy.trans hs')) with h₁|h₁
    · refine Or.inl (Finset.mem_inter.mpr ⟨?_,subset_neighborhood V
        (mem_thick.mpr ⟨hb',_,hy,hxy.trans hs'⟩)⟩)
      rw [← hl]
      exact Finset.mem_image_of_mem _ h₁
    exact Or.inr (hl ▸ column _ (Finset.mem_image_of_mem _ h₁))
  obtain ⟨hy,hy'⟩ := Finset.mem_sdiff.mp hy
  exact hs'.trans (thick_far hx (hN hy) hy')

abbrev Island (f : Curve) : Prop := Guard.IslandFor (Column f)

theorem island (f : Curve) (hblock : Sheet.Block) (hd : Guard.Dense)
    (hm : Sheet.Moment) (ha : Small) : Island f :=
  Guard.island_for (Column f) (1/2) (fun hr hw hz => column_norm f hr hw hz)
    (classical f (complete f hblock hd)) hm ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
