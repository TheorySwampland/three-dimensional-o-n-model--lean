module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Infinity.Mass
import Mathlib.Tactic.Linarith

/-! # Lower bound on the limiting margin cost

Only the positive part of the difference from the tilted sector is
needed. The patch controls this part at each fixed point, and the
two half-disk estimates give an integrable bound on the entire ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

variable {S : Finset Sweep.Site → ℝ} {b R e p d L K : ℝ}

def width (e : ℝ) (n : ℕ) := 2 * ((n : ℝ) + e / tan (angle n))

theorem tangent (n : ℕ) : 0 < tan (angle n) :=
  tan_pos_of_pos_of_lt_pi_div_two (angle_mem n).1 (angle_mem n).2

theorem reach (e : ℝ) (n : ℕ) : e / tan (angle n) ≤ width e n / 2 := by
  unfold width
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem width_half (hp : 0 < e) : Tendsto (fun n => width e n / 2) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold width
  linarith only [div_pos hp (tangent n)]

def endRead (S : Finset Sweep.Site → ℝ) (e : ℝ) (n : ℕ) :=
  (Ioo 0 (width e n / 2)).indicator (read S e (width e n))

def loss (S : Finset Sweep.Site → ℝ) (e : ℝ) (n : ℕ) (p : ℝ) :=
  max (tilted S (angle n) p - endRead S e n p) 0

theorem measurable_endRead (S : Finset Sweep.Site → ℝ) (e : ℝ) (n : ℕ) :
    Measurable (endRead S e n) :=
  (measurable_read S e _).indicator measurableSet_Ioo

theorem measurable_loss (S : Finset Sweep.Site → ℝ) (e : ℝ) (n : ℕ) :
    Measurable (loss S e n) :=
  ((measurable_tilted S _).sub (measurable_endRead S e n)).max measurable_const

theorem endRead_abs (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (e : ℝ) (n : ℕ) (p : ℝ) :
    |endRead S e n p| ≤ Erase.B S p := by
  unfold endRead
  by_cases hp : p ∈ Ioo 0 (width e n / 2)
  · rw [indicator_of_mem hp]
    exact read_abs hs he hf hp e
  rw [indicator_of_notMem hp,abs_zero]
  exact Erase.B_nonneg hs he p

theorem loss_norm (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (e : ℝ) (n : ℕ) (hp : 0 < p) :
    ‖loss S e n p‖ ≤ Erase.B S p + Erase.B S p := by
  rw [Real.norm_eq_abs,loss,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add (tilted_abs hs he (angle_mem n) hp) (endRead_abs hs he hf e n p))))
    (add_nonneg (Erase.B_nonneg hs he p) (Erase.B_nonneg hs he p))

theorem loss_limit (hs : StripEntropy S b) (hf : Inner.FlipInvariant S)
    (hp : 0 < e) (hy : 0 < p) : Tendsto (fun n => loss S e n p) atTop (𝓝 0) := by
  have h := (Scale.Cap.patch_limit hs hy angle_limit
    (D := fun n => sector p (angle n)) (fun _ => measurable_sector ..)).abs
  rw [abs_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact .of_forall fun _ => le_max_right _ _
  filter_upwards [(width_half hp).eventually (eventually_gt_atTop p)] with n hn
  have hmem : p ∈ Ioo 0 (width e n / 2) := ⟨hy,hn⟩
  rw [loss,endRead,indicator_of_mem hmem,← sector_eq S (angle_mem n)]
  refine max_le ?_ (abs_nonneg _)
  rw [abs_sub_comm]
  exact (sub_le_sub_left (lower hs hf hmem (tangent n) (reach e n)) _).trans (le_abs_self _)

theorem integral_loss (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hp : 0 < e) : Tendsto (fun n => ∫ p in Ioi 0, loss S e n p) atTop (𝓝 0) := by
  have hi := Erase.integrable_B hs he hK hh
  have hu : (∫ _p in Ioi (0:ℝ), (0:ℝ)) = 0 := integral_zero _ _
  conv_rhs => rw [← hu]
  apply tendsto_integral_of_dominated_convergence (fun p => Erase.B S p + Erase.B S p)
    (fun n => (measurable_loss S e n).aestronglyMeasurable) (hi.add hi)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hy
    exact loss_norm hs he hf e n hy
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hy
  exact loss_limit hs hf hp hy

def lowerFee (S : Finset Sweep.Site → ℝ) (e : ℝ) (n : ℕ) :=
  (∫ p in Ioi 0, tilted S (angle n) p) - ∫ p in Ioi 0, loss S e n p

theorem lowerFee_le (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K) (e : ℝ) (n : ℕ) :
    lowerFee S e n ≤ fee S e (width e n) := by
  have hi := Erase.integrable_B hs he hK hh
  have hl : IntegrableOn (loss S e n) (Ioi 0) := by
    refine (hi.add hi).mono' (measurable_loss S e n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact loss_norm hs he hf e n hp
  have hr : IntegrableOn (endRead S e n) (Ioi 0) := by
    refine hi.mono' (measurable_endRead S e n).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact endRead_abs hs he hf e n p
  have ht := integrable_tilted hs he hK hh (angle_mem n)
  have hc : (∫ p in Ioi 0, endRead S e n p) = fee S e (width e n) := by
    rw [endRead,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self]
    rfl
  rw [lowerFee,← hc,← integral_sub ht hl]
  refine integral_mono (ht.sub hl) hr (fun p => ?_)
  exact sub_le_comm.mp (le_max_left _ _)

theorem lowerFee_limit (hs : StripEntropy S b) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hp : 0 < e) :
    Tendsto (lowerFee S e) atTop (𝓝 (stripCeiling S / 2)) := by
  have h := (mass_limit hs he hf hK hh).sub (integral_loss hs he hf hK hh hp)
  rw [sub_zero] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
