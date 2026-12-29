module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Information
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conditional amplitude estimates transfer the classical curved-slit bound to the island entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Arm.Opening.Guard
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (layer sample place record)
open Prior (flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem classical (hν : IsFreeBoundaryState betaChi ν) (f : Curve) (h : Complete ν f) {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) : ∃ w : ℝ, 0 < w ∧ w ≤ 1/2 ∧ ∀ᶠ r : ℝ in atTop,
      ∀ ω : Circle × ℂ, ω.2 ∈ Sweep.cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
        M ⊆ layer n → X ⊆ layer n \ M → (∀ i ∈ X, position ω i ∈ Column f w r) →
        (∀ i ∈ layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
          Prior.cmi (sample n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) ≤ ε := by
  obtain ⟨w,hw,h⟩ := h (s/8) (ε/2) (by positivity) (by positivity)
  refine ⟨min w (1/2),lt_min hw (by norm_num),min_le_right ..,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with r hr h₀
  intro ω hω
  let m := ⌈3*r + 2 + s/4*r + 1⌉₊
  have hm : 3*r + 2 + s/4*r + 1 ≤ m := Nat.le_ceil _
  filter_upwards [window_bound hν (box m) (half_pos hε),eventually_subset_box (box m)] with n hn hb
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
  refine (Prior.Sheet.reduce (Finset.Subset.refl _) (hN.trans hb) (flat_box hM) hV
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

private theorem island_of_complete (hν : IsFreeBoundaryState betaChi ν) (f : Curve) (h : Complete ν f)
    (hm : Moment) (ha : Prior.Small) : Island f := by
  intro s δ hs hδ
  obtain ⟨p,C,hp,hC,hm⟩ := hm 2 1
  obtain ⟨C₀,hC₀,ha⟩ := ha p hp
  have hq : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one (by linarith only [hp])).mpr hp)
  let K := ⌈(4+s)/(s/64)⌉₊
  let A : ℝ := (2*(cells K).card : ℕ) * (1+C)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hC])
  obtain ⟨ε,hε,he⟩ := choose_small hq (mul_nonneg hC₀ (show 0 ≤ 1+A by linarith only [hA])) hδ
  obtain ⟨w,hw,hw',hl⟩ := classical hν f h hs hε
  refine ⟨w,hw,?_⟩
  filter_upwards [hl,eventually_ge_atTop (3:ℝ),
    (tendsto_id.const_mul_atTop hs).eventually_ge_atTop 64] with r hr h₃ h₆₄
  intro ω hω
  have h₀ : 0 < r := by linarith only [h₃]
  filter_upwards [hr ω hω,eventually_ge_atTop ⌈(4+s)*r + 16*(s/64*r)⌉₊] with n hn hn'
  intro M X hM hX hc hd
  rcases X.eq_empty_or_nonempty with rfl|hX'
  · exact ((Plane.record_law n).empty M hM).trans_le hδ.le
  have hx : X ⊆ layer n := hX.trans Finset.sdiff_subset
  have hb : ∀ i ∈ X, ‖place i‖ ≤ 3*r + 2 := fun i hi =>
    bounded hω rfl (by rw [spot_place]; exact column_norm f h₀.le hw' (hc i hi))
  have h₆₄' : 64 ≤ s*r := h₆₄
  have hk : (4+s)*r ≤ K*(s/64*r) := by
    have h₁ : 4+s ≤ K*(s/64) :=
      (div_le_iff₀ (show 0 < s/64 by positivity)).mp (Nat.le_ceil ((4+s)/(s/64)))
    have h₂ := mul_le_mul_of_nonneg_right h₁ h₀.le
    linarith only [h₂]
  have hu := excess_moment (K := K) (ω := ω) hm hp hC h₆₄' hk h₃ (Nat.ceil_le.mp hn')
    hM hX hX' hb hd
  have hroof := roof (ρ := s/2*r) hM hX (by linarith only [h₆₄']) fun i hi j hj hij =>
    hd i hi j hj ((position_le ω i j).trans (hij.trans_eq (by ring)))
  have hz := hn M X hM hX hc hd
  have hz' : 0 ≤ Prior.cmi (sample n) (flat M) (flat X) (flat (layer n \ (M ∪ X))) :=
    Prior.Volume.cmi_nonneg (flat_box hM) (flat_box hx) (flat_box Finset.sdiff_subset)
      (Finset.disjoint_left.mpr fun x h₁ h₂ => by
        obtain ⟨i,hi,rfl⟩ := flat_mem.mp h₁
        exact (Finset.mem_sdiff.mp (place_mem.mp h₂)).2 (Finset.mem_union_right _ hi))
  refine (ha n M X _ _ hroof A hA hu).trans (le_trans ?_ he)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min zero_le_one hz')
    ((min_le_right ..).trans hz) hq.le) (mul_nonneg hC₀ (by linarith only [hA]))

theorem island (hν : IsFreeBoundaryState betaChi ν) (f : Curve) : Island f :=
  island_of_complete hν f (complete hν f) Prior.Sheet.moment Prior.small_bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
