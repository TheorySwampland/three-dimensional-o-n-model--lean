module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Read

/-! The terminal average on an intact chart. Only the panel needs to
embed in the lattice. The external point and the graph outside the
chart may be arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open Filter MeasureTheory NonGaussian Bridge Threshold
open Critical (slidingConstant slidingConstant_pos)

structure Panel {I E : Type} [Fintype I] [Fintype E]
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (g : Bridge.Graph I E) (q : I → ℝ) (loc : I → Site) (T : Finset I) : Prop where
  injective : Set.InjOn loc ↑T
  span : ∀ i ∈ T, ∀ j ∈ T, loc i - loc j ∈ box (32*2^v)
  clean : ∀ i ∈ T, q i = 1
  lower : ∀ i ∈ T, ∀ j ∈ T, twoPoint ν (loc i - loc j) / 2 ≤ response g q i j
  upper : ∀ i ∈ T, ∀ j ∈ T, response g q i j ≤ 2 * twoPoint ν (loc i - loc j)

def Mean (ν : ProbabilityMeasure (SpinConfiguration 2)) (d : ℝ) (v : ℕ) : Prop :=
  ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {q : I → ℝ} {loc : I → Site} {T : Finset I},
    Panel ν v g q loc T → ∀ (a : I) (z : I), z ∈ T →
      d * (∑ j ∈ T, response g q a j) ≤ (↑(2^v:ℕ):ℝ)^3 * response g q a z

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {d : ℝ}
    {I E : Type} [Fintype I] [Fintype E]
    {g : Bridge.Graph I E} {q : I → ℝ} {loc : I → Site} {T Y : Finset I}

theorem Panel.total (h : Panel ν v g q loc T) (hν : IsFreeBoundaryState betaChi ν)
    (b : I) (hb : b ∈ T) :
    ∑ j ∈ T, response g q b j ≤ 2 * (slidingConstant * (↑(32:ℕ):ℝ)^2 * boxSum ν (2^v)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (NearLeg.box_multiple hν (by positivity)
    (by decide : 0 < 32)) zero_le_two)
  rw [boxSum,Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun j => loc b - loc j)
    (fun _ hx _ hy he => h.injective hx hy (sub_right_inj.mp he)) ?_
    (fun j hj => h.upper b hb j hj)
    (fun _ _ _ => mul_nonneg zero_le_two (twoPoint_nonneg hν _))
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  exact h.span b hb j hj

variable [DecidableEq I]

theorem Panel.bound (h : Panel ν v g q loc T) (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) {z : I} (hz : z ∈ T)
    (hl : ∀ j ∈ T, d * boxDensity ν (2^v) ≤ response g q z j) (a : I) :
    d / (8 * slidingConstant * (↑(32:ℕ):ℝ)^2) * (∑ j ∈ T, response g q a j) ≤
      (↑(2^v:ℕ):ℝ)^3 * response g q a z := by
  have hp := boxSum_pos hν (2^v)
  have hs := slidingConstant_pos
  have hm := Marked.mean h.clean (h.clean z hz)
    (mul_pos hd (boxDensity_pos hν (by positivity)))
    (show 0 ≤ 2 * (slidingConstant * (↑(32:ℕ):ℝ)^2 * boxSum ν (2^v)) by positivity)
    hl (h.total hν) a
  rw [boxDensity] at hm
  field_simp at hm ⊢
  linarith only [hm]

theorem mean (hν : IsFreeBoundaryState betaChi ν) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ v : ℕ in atTop, Height.Local.outerRecord ν v → Mean ν d v := by
  obtain ⟨c,hc,he⟩ := axial_lower_record hν (3*32)
  have hs := slidingConstant_pos
  refine ⟨(c/2)/(8 * slidingConstant * (↑(32:ℕ):ℝ)^2),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 3] with i hi
  intro hr I E _ _ _ g q loc T h a z hz
  refine h.bound hν (half_pos hc) hz ?_ a
  intro w hw
  have hl := he i hi hr
  rw [← boxDensity_dyadic,Nat.mul_assoc 3] at hl
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (hl.trans (Charge.twoPoint_axis_le hν
    (Charge.Cube.l1_le (h.span z hz w hw)))) zero_le_two).trans (h.lower z hz w hw)

theorem Mean.tile (h : Mean ν d v) (hd : 0 < d) (hp : Panel ν v g q loc T)
    (hy : Y ⊆ T) (hc : (2^v)^3 ≤ Y.card) (a : I) :
    d * (∑ j ∈ T, response g q a j) ≤ ∑ j ∈ Y, response g q a j := by
  have ht := Marked.enlarged_row Y T a (by positivity : 0 < (↑(2^v:ℕ):ℝ)^3)
    hd (by exact_mod_cast hc) (fun j hj => h hp a j (hy hj))
  rwa [one_div,le_inv_mul_iff₀ hd] at ht

open Bridge.Prediction (region_mono)
open Relative.Probe (frame_inside)
open Height.Local (block_in mem_block)
variable {Ω : Type} [MeasurableSpace Ω] {z : Stage I E Ω}

omit [Fintype E] [DecidableEq I] in
theorem Stage.targets_subset (z : Stage I E Ω) (x : I) : z.targets x ⊆ z.panel x := by
  intro j hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,frame_inside _ _ ?_⟩
  exact region_mono _ (by omega : 2^z.s.v ≤ 8*2^z.s.v)
    (block_in _ _ (mem_block.mpr (Finset.mem_filter.mp hj).2))

theorem Stage.full (h : Mean ν d z.s.v) (hd : 0 < d)
    (hp : ∀ x ∈ z.ends, ∀ q, z.Fresh x q → Panel ν z.s.v z.graph q z.loc (z.panel x))
    (hc : ∀ x ∈ z.ends, (2^z.s.v)^3 ≤ (z.targets x).card) : z.Full d :=
  fun x hx q hq a => h.tile hd (hp x hx q hq) (z.targets_subset x) (hc x hx) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
