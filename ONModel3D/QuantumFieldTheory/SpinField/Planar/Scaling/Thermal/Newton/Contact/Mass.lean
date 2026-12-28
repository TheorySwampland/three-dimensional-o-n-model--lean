module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Geometry

/-! Work with the unnormalized endpoint sum throughout. The small
difference between the free-volume mass and the infinite-volume
second moment is absorbed at fixed temperature and radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge Record.Contact
open NonGaussian.Mesh (boxVariance boxDeficit)
open scoped Classical ENNReal Topology

variable {β ε : ℝ} {j N : ℕ}

abbrev nonneg (b : Band) : 0 ≤ (b : ℝ) := (in_band b.property).1.le

def full (b : Band) (j : ℕ) : ℝ := 2 * boxVariance (XY.freeState b) (2 ^ j)

def sumWeight (hb : 0 ≤ β) (j N : ℕ) : ℝ :=
  (∑' u : Leg N, Record.Contact.weight hb j u).toReal

theorem positive_full (b : Band) (j : ℕ) : 0 < full b j := by
  have hp : 0 < boxSum (XY.freeState b) (2 ^ j) := positive (in_band b.property) _
  exact mul_pos zero_lt_two (lt_of_lt_of_le (by positivity) ((input b).boxVariance_lower _))

theorem free_nonneg (hb : 0 ≤ β) (N : ℕ) (x y : Site) :
    0 ≤ freeResponse hb (box N) x y := by
  unfold freeResponse
  split
  · exact response_nonneg ..
  · exact le_rfl

theorem sumWeight_eq (hb : 0 ≤ β) (j N : ℕ) :
    sumWeight hb j N = ∑ x ∈ box (2^j), ∑ y ∈ box (2^j), freeResponse hb (box N) x y := by
  rw [sumWeight,weight_total,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    window,Finset.sum_product]
  simp only [ENNReal.toReal_ofReal (free_nonneg hb ..)]

theorem full_eq (b : Band) (j : ℕ) :
    full b j = Deficit.between b (box (2^j)) (box (2^j)) := by
  have h := Deficit.flux_pair b (box (2^j)) (box (2^j)) 1 0
  simp only [← sq, Deficit.flux_second,one_pow,one_mul] at h
  unfold full
  linarith

theorem sumWeight_limit (b : Band) (j : ℕ) :
    Tendsto (sumWeight (nonneg b) j) atTop (𝓝 (full b j)) := by
  rw [full_eq,Deficit.between]
  simp_rw [show sumWeight (nonneg b) j = fun N =>
    ∑ x ∈ box (2^j), ∑ y ∈ box (2^j), freeResponse (nonneg b) (box N) x y from
      funext (sumWeight_eq _ j)]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    tendsto_freeResponse _ eventually_subset_box x y

theorem meet_split (hb : 0 ≤ β) (j N : ℕ) :
    (pair hb j (miss (N := N))).toReal + (pair hb j (meet (N := N))).toReal =
      sumWeight hb j N ^ 2 := by
  have hm : Bounded (miss (N := N)) := ⟨1,fun _ _ => by unfold miss; split <;> decide⟩
  have hh : Bounded (meet (N := N)) := ⟨1,fun _ _ => by unfold meet; split <;> decide⟩
  rw [← ENNReal.toReal_add (pair_finite hb j hm) (pair_finite hb j hh),sumWeight,
    ← ENNReal.toReal_pow]
  refine congrArg ENNReal.toReal ?_
  rw [pair,pair,← tsum_add,sq,← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [← tsum_add,← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [← add_mul,← Nat.cast_add,miss_meet,Nat.cast_one,one_mul]

theorem meet_lower (b : Band) (j : ℕ) (hε : 0 < ε)
    (hg : ε ≤ Charge.gap (XY.freeState b) (2^j)) :
    ∀ᶠ N in atTop, ε / 2 * full b j ^ 2 ≤
      (pair (nonneg b) j (meet (N := N))).toReal := by
  have hp := positive_full b j
  have hv : 0 < boxVariance (XY.freeState b) (2^j) := by
    unfold full at hp
    linarith
  rw [gap_eq b (by positivity : 0 < 2^j),le_div_iff₀ (by norm_num),
    le_div_iff₀ (by positivity)] at hg
  have hc := ((sumWeight_limit b j).pow 2).eventually_const_lt
    (sub_lt_self (full b j ^ 2) (show 0 < ε / 2 * full b j ^ 2 by positivity))
  filter_upwards [hc,eventually_subset_box (box (2^j))] with N hm hN
  have hd := disjoint_bound (nonneg b) hN
  rw [Charge.integral_total_fourth (input b).symmetric] at hd
  have hs := meet_split (nonneg b) j N
  unfold full at hm ⊢
  unfold boxDeficit at hg
  linarith only [hm,hd,hs,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
