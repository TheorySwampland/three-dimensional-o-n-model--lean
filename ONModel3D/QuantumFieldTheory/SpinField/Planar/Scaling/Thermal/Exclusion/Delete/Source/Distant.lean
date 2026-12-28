module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Mixed

/-! A translated local preparation in the far exterior. Its prediction
is taken in its own coordinates. A cut-weighted expectation at the
origin costs only this one local prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing mem_crossing)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Visible.Cut (boundary)
open Wall (vacuum)
open scoped Topology
open Single (depth)
open Wall (nearScale farScale Geometry)

variable {B K n : ℕ} {p : Wall.Pair} {d M : ℝ}
open Stress.Fixed (prediction)

variable {s r : ℕ} {x : Site} {X : Wall.Observable}

theorem rim_away (hs : s ≤ n) (hx : 40 * (n : ℝ) ≤ ‖x‖) :
    ∀ u ∈ Door.rim s, 32 * (n : ℝ) ≤ ‖u - x‖ := by
  intro u hu
  linarith only [hx, (Door.mem_rim.mp hu).2, norm_sub_norm_le x u,
    norm_sub_rev x u, Nat.cast_nonneg (α := ℝ) s, show (s : ℝ) ≤ n by exact_mod_cast hs]

theorem distant (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {s r : ℕ} {x : Site} {X : Wall.Observable},
      1 ≤ s → 1 ≤ r → 40 * (r : ℝ) ≤ ‖x‖ → 40 * (s : ℝ) ≤ ‖x‖ →
      DependsOn X (box r : Set Site) →
      (∫ σ, Cover.density (Door.cuts s) σ * X (shift x σ) ∂vacuum) ≤ C * prediction X r := by
  obtain ⟨C,hC,h⟩ := Door.mixed_at free_at_chi ht Unit Unit (by norm_num : (0 : ℝ) < 32)
  refine ⟨C,hC,?_⟩
  intro s r x X hs hr hxr hx hd
  let N := ⌊‖x‖ / 40⌋₊
  have hs' : s ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by linarith only [hx])
  have hr' : r ≤ N := (Nat.le_floor_iff (by positivity)).mpr (by linarith only [hxr])
  have hn : 40 * (N : ℝ) ≤ ‖x‖ := by
    linarith only [show (N : ℝ) ≤ ‖x‖ / 40 from Nat.floor_le (by positivity)]
  have hx' : x ∈ box (100 * N) := by
    rw [Critical.mem_box_norm, Nat.cast_mul, Nat.cast_ofNat]
    have ho : (1 : ℝ) ≤ N := by exact_mod_cast hs.trans hs'
    linarith only [ho,show ‖x‖ / 40 < (N : ℝ) + 1 from Nat.lt_floor_add_one _]
  have hu : Door.rim s ⊆ box (100 * N) := by
    intro y hy
    rw [Critical.mem_box_norm, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [(Door.mem_rim.mp hy).2, Nat.cast_nonneg (α := ℝ) s,
      show (s : ℝ) ≤ N by exact_mod_cast hs']
  have hg := h N r hr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr') (by norm_num))
    (fun _ => Door.cuts s) (fun _ => Door.rim s) (fun _ => x) (fun _ => X)
    (fun _ _ => 1) (fun _ => Door.cuts_rim hs) (fun _ => hu) (fun _ => hx')
    (fun _ _ he => (he (Subsingleton.elim _ _)).elim)
    (fun _ _ he => (he (Subsingleton.elim _ _)).elim)
    (fun _ _ => rim_away hs' hn) (fun _ => X.continuous) (fun _ => hd)
    (fun _ => continuous_const) (fun _ _ _ _ => rfl) (fun _ _ => by simp)
  simp only [Fintype.prod_unique,mul_one] at hg
  simp_rw [mul_comm (Cover.density _ _)]
  exact (le_abs_self _).trans hg

theorem translated_far (hr : 40 * (r : ℝ) ≤ ‖x‖) (hx : 40 * (↑(4 * B * n : ℕ) : ℝ) ≤ ‖x‖)
    (hd : DependsOn X (box r : Set Site)) :
    DependsOn (fun σ => X (shift x σ)) (far (depth B K n false)) := by
  let s := 4 * B * n
  have hu := Door.near_shift x X.continuous hd
  obtain ⟨_,T,hT,hy⟩ := hu
  refine hT.mono ?_
  intro y hm
  have h := hy y hm
  have he : depth B K n false = 4 * s := by
    change 16 * B * n = _
    unfold s
    ring
  change 3 * (depth B K n false : ℝ) ≤ 2 * ‖y‖
  rw [he,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,hx,hr,norm_sub_norm_le x y,norm_sub_rev x y,norm_nonneg x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
end
