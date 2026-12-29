module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Layer.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Away from the exceptional heights the column is tested twice.
First release the distant part of the record, then use the slit
estimate wherever the record is complete off the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open Arm.Opening.Guard (Thin Slit Corner Flat Column spot spot_le release successive widen)
open scoped Classical

def family (a L e : ℝ) : Set (Set ℂ) := {Z | ∀ u ≤ a*L, Crossing Z L e u}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℝ}

theorem section_bound (hν : IsFreeBoundaryState betaChi ν)
    (ht : Thin ν) (hl : Slit ν) (hc : Corner ν) (ha : 0 < a) :
    Local ν (family a) := by
  intro s ε hs hε
  obtain ⟨m,hm⟩ := hc (ε/16) (by positivity)
  let κ := min a (min s (s/(7*((m:ℝ)+1))))
  have hκ : 0 < κ := by unfold κ; positivity
  have ka : κ ≤ a := min_le_left ..
  have ks : κ ≤ s := (min_le_right ..).trans (min_le_left ..)
  have km : κ*(7*((m:ℝ)+1)) ≤ s :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨w₁,hw₁,h₁⟩ := ht (κ/2) (ε/16) (by positivity) (by positivity)
  obtain ⟨w₂,hw₂,h₂⟩ := hl (κ/2) (ε/16) (by positivity) (by positivity)
  let w := min κ (min w₁ w₂)
  have hw : 0 < w := by unfold w; positivity
  have wk : w ≤ κ := min_le_left ..
  have ws : w ≤ w₁ := (min_le_right ..).trans (min_le_left ..)
  have wf : w ≤ w₂ := (min_le_right ..).trans (min_le_right ..)
  have hn : Tendsto (fun r : ℝ => ⌈6*(κ*r)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_id.const_mul_atTop hκ).const_mul_atTop (by positivity))
  refine ⟨w,hw,?_⟩
  filter_upwards [h₁,h₂,hn.eventually hm,eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_mul_atTop hκ).eventually_ge_atTop 1] with r g₁ g₂ g₃ hr hr'
  intro ω hω e _ he Z hZ J P Q hJ hP hj hp hn hq
  obtain ⟨H,hH,hcross⟩ := hZ _ (mul_le_mul_of_nonneg_right ka hr.le)
  have hrx (x) (hx : x ∈ P) : |(spot ω x).re| ≤ κ*r :=
    (hp x hx).1.trans (mul_le_mul_of_nonneg_right wk hr.le)
  let B := P.filter fun x => bare Z (κ*r) (spot ω x)
  let C := P.filter fun x => filled Z r e (κ*r) (spot ω x)
  have hB : B ⊆ P := Finset.filter_subset _ _
  have hC : C ⊆ P := Finset.filter_subset _ _
  have hK (k) : pin ω (κ*r) P k ⊆ P := Finset.filter_subset _ _
  have hparts : P ⊆ B ∪ C ∪ H.biUnion (pin ω (κ*r) P) := by
    intro x hx
    rcases hcross (spot ω x) (hrx x hx) with h|h|⟨t,ht,h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h⟩))
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr ⟨hx,h⟩⟩)
  have hsr : 0 < s*r := by positivity
  have hkr : 0 < κ/2*r := by positivity
  have hsk : κ/2*r ≤ s*r := mul_le_mul_of_nonneg_right (by linarith only [ks,hκ]) hr.le
  have hd : Disjoint P Q := Finset.disjoint_left.mpr fun x hx hy => by
    have h := hq x hx x hy
    rw [sub_self,norm_zero] at h
    exact hsr.not_ge h
  have column {v : ℝ} (hv : w ≤ v) {x : Site} (hx : x ∈ P) : spot ω x ∈ Column v r :=
    ⟨(hp x hx).1.trans (mul_le_mul_of_nonneg_right hv hr.le),(hp x hx).2⟩
  have hb : Layer.cmi ν J B Q ≤ ε/16 := by
    have hh : ∀ x ∈ B, ∀ y ∈ Q ∪ J, κ/2*r ≤ ‖x - y‖ := fun x hx y hy => by
      rcases Finset.mem_union.mp hy with hy|hy
      · exact hsk.trans (hq x (hB hx) y hy)
      have h := (Finset.mem_filter.mp hx).2 (spot ω y) (hj y hy)
      have h₀ := spot_le ω y x
      rw [norm_sub_rev y x] at h₀
      linarith only [h,h₀]
    have h := release (A := ∅) (J := J) (P := B) hν (Finset.subset_union_left : Q ⊆ Q ∪ J)
      (by simp) (Finset.disjoint_left.mpr fun x hx hy => by
        have h := hh x hx x hy
        rw [sub_self,norm_zero] at h
        exact hkr.not_ge h)
    rw [Finset.inter_empty] at h
    exact h.trans (g₁ ω hω B (Q ∪ J) (fun x hx => hP x (hB hx)) (fun x hx => column ws (hB hx)) hh)
  have flat {U : Finset Site} (h : U ⊆ P) : Flat (J ∪ U) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · exact hJ x hx
    exact hP x (h hx)
  have hcf : Layer.cmi ν (J ∪ B) C Q ≤ ε/16 := by
    refine g₂ ω hω (J ∪ B) C Q (flat hB) (fun x hx => hP x (hC hx))
      (fun x hx => column wf (hC hx)) (fun x h₀ y hy hxy => ?_)
      fun x hx y hy => hsk.trans (hq x (hC hx) y hy)
    have h : ‖spot ω x - spot ω y‖ ≤ κ*r := by linarith only [spot_le ω x y,hxy]
    rcases (Finset.mem_filter.mp hy).2 (spot ω x) h with h|h
    · exact Or.inl (Finset.mem_union_left _ (hn x h₀ y (hC hy) (hxy.trans hsk) h))
    exact Or.inr ⟨h.1.trans (mul_le_mul_of_nonneg_right (he.trans wf) hr.le),h.2⟩
  have hk := pin_bound (ν := ν) (Q := Q) (show 0 < ε/16 by positivity)
    (show 1 ≤ κ*r from hr') g₃ (flat (Finset.union_subset hB hC)) hP hrx
    (fun x hx y hy => le_trans (by linarith only [mul_le_mul_of_nonneg_right km hr.le])
      (hq x hx y hy)) H
  have h₀ := widen (J := J) hν hparts (Finset.Subset.refl Q) (hd.mono_left
    (Finset.union_subset (Finset.union_subset hB hC) (Finset.biUnion_subset.mpr fun k _ => hK k)))
  rw [successive,successive] at h₀
  have h₁ : (H.card : ℝ) ≤ 13 := by exact_mod_cast hH
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ε/16 by positivity)
  exact (h₀.trans (add_le_add (add_le_add hb hcf) hk)).trans (by linarith only [h₂,hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
end
