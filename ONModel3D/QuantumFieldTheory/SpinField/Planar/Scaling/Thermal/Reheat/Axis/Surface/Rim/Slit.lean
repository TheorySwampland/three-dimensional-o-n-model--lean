module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Wide
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Pass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform costs for a slit with two endpoints. Use a common
separation bound on large scales and the one-site bound below it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Rim hiding wide slit
open Equator.Arm.Slot Equator.Arm.Slot.Step.Jump
open Equator.Arm.Opening

section

open UniqueCFT.Entropy.Partition
open Equator.Arm.Opening.Finite

variable {β : Length.Band} {q s R c : ℝ} {A C T : Set ℂ}
  (d : SlitWide q s R A C T) (ω : Circle × ℂ)

theorem pointwise (hs : 0 < s) (hu : q ≤ 1/8000)
    (ha : Sweep.Window A) (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hcost : ∀ᶠ n in atTop, Surface.Region.Bound β q s R c d.o ω (d.support ω) n) :
    ∀ᶠ n in atTop,
      cmi (record β n ∅) (sites ω A) (sites ω C) (sites ω T) ≤
        3*(c*(R/s)^2) +
        fee (record β n ∅) (sites ω (d.left.lip q))
          (sites ω (d.left.high q)) (sites ω d.left.low) +
        fee (record β n ∅) (sites ω (d.right.lip q))
          (sites ω (d.right.high q)) (sites ω d.right.low) := by
  have hr := d.span
  rw [norm_sub_rev] at hr
  filter_upwards [hcost,Equator.Plane.Limit.eventually_layer (sites ω A),
    Equator.Plane.Limit.eventually_layer (sites ω T),Equator.Plane.Limit.eventually_layer (sites ω C),
    d.left.cap d.right hs hu d.span ha hc ht ω (d.keep ω),
    d.right.cap d.left hs hu hr ha hc ht ω (d.keep ω)] with n h hA hT hC hl hr'
  have hAT := sites_disjoint ha ht d.hAT ω
  have hAC := sites_disjoint ha hc d.hAC ω
  have hTC := sites_disjoint ht hc d.hTC ω
  have hYY := d.marked_subset ω
  have hY : d.a ω ∪ d.b ω ⊆ sites ω C := hYY.trans Finset.sdiff_subset
  have hWY : Disjoint (sites ω d.W) (d.a ω ∪ d.b ω) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hYY hj)).2 hi
  have hU := d.endPart_subset ω
  have ext := d.extent_at ω ha hc
  refine Cut.two (K₂ := d.other ω) (Y₁ := d.a ω) (Y₂ := d.b ω)
    (c := c*(R/s)^2) (record_law β n) hA hT hC hAT hAC hTC (d.wall_subset ω hc)
    (d.key_subset ω hc) rfl (d.left_subset ω) (d.right_subset ω)
    (d.left.record_disjoint d.right hs hu d.span ω (d.keep ω)) hU ?_ ?_ ?_ hl hr'
  · exact h _ _ _ Finset.subset_union_left (Finset.union_subset hT
      ((d.other_subset ω).trans hC)) (Finset.empty_subset _)
      (by simp) (by simp) (fun i hi => ext i (Finset.mem_union_left _ hi))
      (fun _ hi _ hj => d.cross_distance ω ha hc ht hi hj)
  · refine h _ _ _ (Finset.sdiff_subset.trans Finset.subset_union_right)
      Finset.sdiff_subset (hY.trans hC) (hWY.mono_left Finset.sdiff_subset) ?_
      (fun i hi => ext i (Finset.mem_union_right _ (Finset.mem_sdiff.mp hi).1))
      (fun _ hi _ hj => d.outer_distance ω hc ht hi (Finset.mem_sdiff.mp hj).2)
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ (hY hj))
  refine h _ _ _ (hU.trans Finset.subset_union_right)
    (Finset.union_subset (Finset.union_subset hA hT)
      (Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hC))) (hY.trans hC)
    (hWY.mono_left hU) ?_ (fun i hi => ext i (Finset.mem_union_right _ (hU hi)))
    (fun _ hi _ hj => d.inner_distance ω hs hu ha hc ht hi hj)
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨hAC.mono_right hY,hTC.mono_right hY⟩,
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hi).2 hj⟩

end

section

open Equator.Arm.Buffer

variable {A C T P H B Q J D : Set ℂ}

theorem pass (β : Length.Band) (ha : Sweep.Window A)
    (hc : Sweep.Window C) (ht : Sweep.Window T)
    (hp : Sweep.Window P) (hh : Sweep.Window H) (hb : Sweep.Window B)
    (hq : Sweep.Window Q) (hj : Sweep.Window J) (hd : Sweep.Window D)
    {c : ℝ}
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop,
      cmi (record β n ∅) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + Finite.fee (record β n ∅) (sites ω P) (sites ω H) (sites ω B) +
          Finite.fee (record β n ∅) (sites ω Q) (sites ω J) (sites ω D)) :
    charge (Surface.entropy β) A C T ≤ 3*c + price (Surface.entropy β) P H B +
      price (Surface.entropy β) Q J D := by
  have hbox := Surface.partition β
  have hω (ω : Circle × ℂ) :
      cmi (Surface.entropy β) (sites ω A) (sites ω C) (sites ω T) ≤
        3*c + reading (Surface.entropy β) P H B ω + reading (Surface.entropy β) Q J D ω := by
    apply le_of_tendsto_of_tendsto _ _ (h ω)
    · exact (((hbox.read _).add (hbox.read _)).sub (hbox.read _)).sub (hbox.read _)
    exact (tendsto_const_nhds.add (Finite.tendsto hbox _ _ _)).add (Finite.tendsto hbox _ _ _)
  obtain ⟨h₁,e₁⟩ := mean (Surface.entropy β) hp hh hb
  obtain ⟨h₂,e₂⟩ := mean (Surface.entropy β) hq hj hd
  have hi := integrable_const (μ := Sweep.law) (3*c)
  refine (integral_mono (Equator.Rim.Pass.integrable _ ha hc ht) ((hi.add h₁).add h₂) hω).trans_eq ?_
  rw [integral_add' (hi.add h₁) h₂, integral_add' hi h₁, e₁, e₂]
  simp

end

variable {q : ℝ}

theorem wide (hb : Sheet.Block) (ha : Amplitude) (hq : 0 < q) (hu : q ≤ 1/8000) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (β : Length.Band) (s R : ℝ), 0 < s → s ≤ R → ∀ {A C T : Set ℂ},
      Sweep.Window A → Sweep.Window C → Sweep.Window T → Nonempty (SlitWide q s R A C T) →
      charge (Surface.entropy β) A C T ≤ D*(R/s)^2 +
        2*G (Surface.entropy β) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
  obtain ⟨N,c,hN,hc,hcost⟩ := Surface.Region.estimate hb ha hq
  let M := siteBound
  let D := 3*c + 80000*|M| * N^2
  refine ⟨D,by unfold D; positivity,?_⟩
  intro β s R hs hR A C T ha hC ht h
  obtain ⟨d⟩ := h
  rcases le_total N s with hNs|hsN
  · have hd := pass β ha hC ht
      (d.left.window_lip q) (d.left.window_high q) d.left.window_low
      (d.right.window_lip q) (d.right.window_high q) d.right.window_low
      (c := c*(R/s)^2)
      (fun ω => pointwise d ω hs hu ha hC ht (hcost β s R hs hNs hR _ _ _))
    rw [d.left.price (entropy_translation β),d.right.price (entropy_translation β)] at hd
    refine hd.trans ?_
    have hm : 3*c ≤ D := le_add_of_nonneg_right (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (R/s))]
  have hR' := hs.trans_le hR
  have ha' := Area.charge_le (strip β) ha hC ht d.o
    (show 0 < 100*R by positivity) (fun z hz => d.extent z (Or.inl (Or.inl hz)))
  refine ha'.trans (le_add_of_le_of_nonneg ?_
    (mul_nonneg zero_le_two (nonneg (Surface.partition β).exterior _ _ _)))
  have hm : 80000*|M| * s^2 ≤ D :=
    le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.le hsN 2) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (sq_nonneg (R/s)))
  change 8 * |M| * (100*R)^2 ≤ _
  apply le_of_eq
  field_simp
  ring

theorem slit (hb : Sheet.Block) (ha : Amplitude) (hq : 0 < q) (hu : q ≤ 1/8000) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (β : Length.Band) {s : ℝ} {A C T : Set ℂ}, 0 < s →
      Sweep.Window A → Sweep.Window C → Sweep.Window T → SlitData q s A C T →
      charge (Surface.entropy β) A C T ≤ D + 2*G (Surface.entropy β) (ρ*s) (ρ*s/8) (q*(ρ*s)) := by
  obtain ⟨D,hD,hw⟩ := wide hb ha hq hu
  refine ⟨D,hD,?_⟩
  intro β s A C T hs ha hc ht d
  simpa only [div_self hs.ne',one_pow,mul_one] using hw β s s hs le_rfl ha hc ht ⟨d.wide⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim
end
