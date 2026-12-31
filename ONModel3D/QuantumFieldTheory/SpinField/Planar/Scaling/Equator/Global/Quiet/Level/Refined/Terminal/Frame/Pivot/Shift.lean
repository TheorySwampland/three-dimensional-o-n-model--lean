module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Pivot.Field

/-! A small physical translation crosses any finite intersection of upright supports in either orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar

open Set Metric Biarc Pivot
open Pivot.Join (patch Data)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L r : ℝ} {y : Space} {z : ℂ} {e : Bool} {p : Patch} {s : Support}

open Filter
open scoped Topology

def direction (e : Bool) : ℂ := if e then 1 else -1

theorem direction_norm (e : Bool) : ‖direction e‖ = 1 := by
  cases e <;> simp [direction]

variable {t : ℝ}

theorem translate_bound (e : Bool) (z : ℂ) (ht : 0 < t) :
    ‖z+t • direction e‖ ≤ ‖z‖+t := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,direction_norm,Real.norm_of_nonneg ht.le,mul_one]

theorem can_reverse (A B : Set Space)
    (up : ∀ u : ℂ, ‖u‖ ≤ 1/1000 → ∀ v ∈ Ioc (0:ℝ) (1/1000), stereo u ∉ A →
      stereo (u+v • (1:ℂ)) ∈ B)
    (hz : ‖z‖ ≤ 1/10000) (ht : t ∈ Ioc (0:ℝ) (1/10000)) (h : stereo z ∉ B) :
    stereo (z+t • direction false) ∈ A := by
  by_contra hn
  have hi := (translate_bound false z ht.1).trans (add_le_add hz ht.2)
  have hu := up _ (hi.trans (by norm_num)) t ⟨ht.1,ht.2.trans (by norm_num)⟩ hn
  rw [show direction false = -(1:ℂ) from rfl,smul_neg,add_assoc,neg_add_cancel,add_zero] at hu
  exact h hu

theorem half_rise (hu : s.Upright) (hz : ‖z‖ ≤ 1/10000)
    (ht : t ∈ Ioc (0:ℝ) (1/10000)) (hn : stereo z ∉ half e s) :
    stereo (z+t • direction e) ∈ half (!e) s := by
  cases e
  · exact can_reverse s.lower s.reverse.lower (fun _ he _ hv => hu.rise he hv) hz ht hn
  exact hu.rise (hz.trans (by norm_num)) ⟨ht.1,ht.2.trans (by norm_num)⟩ hn

theorem side_rise (hu : p.Upright) (hz : ‖z‖ ≤ 1/10000)
    (ht : t ∈ Ioc (0:ℝ) (1/10000)) (hn : stereo z ∉ side e p) :
    stereo (z+t • direction e) ∈ side (!e) p := by
  cases e
  · exact can_reverse p.below p.above (fun _ he _ hv => hu.rise he hv) hz ht hn
  exact hu.rise (hz.trans (by norm_num)) ⟨ht.1,ht.2.trans (by norm_num)⟩ hn

theorem core_rise (hu : p.Upright) (hv : s.Upright) (hz : ‖z‖ ≤ 1/10000)
    (ht : t ∈ Ioc (0:ℝ) (1/10000)) (hn : stereo z ∉ core e p s) :
    stereo (z+t • direction e) ∈ free e p s := by
  by_cases hi : stereo z ∈ side e p
  · exact .inr (half_rise hv hz ht (fun h => hn ⟨hi,h⟩))
  exact .inl (side_rise hu hz ht hi)

theorem push (hu : p.Upright) (hv : s.Upright) (e : Bool) :
    Push (stereo ⁻¹' core e p s) (ball 0 Tent.outer)
      ((stereo ⁻¹' free e p s) ∩ ball 0 (2*Tent.outer)) := by
  refine ⟨direction e,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < Tent.outer by norm_num [Tent.outer]))] with t ht hi
  have ht' : 0 < t := ht
  have hi' : t < Tent.outer := hi
  intro z hz hn
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hz)
  have hm : Tent.outer ≤ 1/10000 := by norm_num [Tent.outer]
  refine ⟨core_rise hu hv (hh.trans hm) ⟨ht',hi'.le.trans hm⟩ hn,mem_ball_zero_iff.mpr ?_⟩
  exact (translate_bound e z ht').trans_lt (by linarith only [hh,hi'])

theorem at_center (g : Data f k a b h L) (e : Bool) :
    stereo 0 ∉ side e (patch f k a b L) := by
  have he : stereo 0 = f.base := (axis_base 0).symm.trans g.base.symm
  rw [side_local g (stereo_unit 0) (by rw [he,sub_self,norm_zero]; linarith only [g.size.1]),
    he,profile,ite_eq_right (by rw [f.tb]; exact lt_irrefl _),f.score_chord _ f.norm_base,
    sub_self,norm_zero,f.nb]
  cases e <;> norm_num [sign]

theorem room (g : Data f k a b h L) (e : Bool) (s : Support) :
    ((stereo ⁻¹' free e (patch f k a b L) s) ∩ ball 0 (2*Tent.outer)).Nonempty := by
  have ht : Tent.outer ∈ Ioc (0:ℝ) (1/10000) := by constructor <;> norm_num [Tent.outer]
  refine ⟨_,.inl (side_rise g.upright (by norm_num : ‖(0:ℂ)‖ ≤ 1/10000) ht (at_center g e)),
    mem_ball_zero_iff.mpr ?_⟩
  exact (translate_bound e 0 ht.1).trans_lt (by norm_num [Tent.outer])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Collar
end
