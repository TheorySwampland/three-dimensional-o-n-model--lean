module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Smooth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The derivative of the marked kernel in the amplitude at its first site, in
infinite volume and for every environment. The box kernels satisfy the marked
expansion in integrated form, which passes to the limit by domination,
continuity/scalar-variance/transport.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Mark (mass mass_pos)
open QuantumFieldTheory.SpinField.Critical.Replacement (tendsto_box)
open scoped Topology

section Finite

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ r : V → ℝ}

theorem hasDerivAt_reading (hs : ∀ x y, J x y = J y x) (ℓ r : V → ℝ) (i j : V) (t : ℝ) :
    HasDerivAt (fun t => Mark.marked J ℓ (Pi.single j 1) i (update r i t) / mass J ℓ (update r i t))
      ((if i = j then 1 else 0) + ∑ k, J i k * Mark.kernel J ℓ (update r i t) k j -
        Mark.marked J ℓ (Pi.single j 1) i (update r i t) / mass J ℓ (update r i t) *
          strain J ℓ (update r i t) i) t := by
  have h1 := Mark.hasDerivAt_marked (J := J) (ℓ := ℓ) (d := Pi.single j 1) i (update r i t)
  have h2 := hasDerivAt_mass hs ℓ (update r i t) i
  simp only [update_idem, update_self] at h1 h2
  have hz := (mass_pos (J := J) (ℓ := ℓ) (update r i t)).ne'
  refine (h1.div h2 hz).congr_deriv ?_
  have h3 : ∑ k, J i k * Mark.kernel J ℓ (update r i t) k j =
      (∑ k, J i k * (update r i t k * Mark.marked J ℓ (Pi.single j 1) k (update r i t))) /
        mass J ℓ (update r i t) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [Mark.kernel]; ring
  have h4 : (Pi.single j (1:ℝ) : V → ℝ) i = if i = j then 1 else 0 := by
    simp [Pi.single_apply]
  rw [h3, h4]
  field_simp

end Finite

variable {β s : ℝ} {a : Site → ℝ} {Λ : Finset Site} {x y : Site} {t u : ℝ}

/-- The force in a box is the expectation of the torque. -/
theorem strain_box (hx : x ∈ Λ) (β s : ℝ) (a : Site → ℝ) :
    strain (inner β Λ) (outer β s Λ a) (within Λ a) ⟨x, hx⟩ = plusBox β s a Λ (torque β s a x) := by
  let M (z : Site) : ℝ := plusBox β s a Λ fun ω => sign (ω x) * sign (ω z)
  have hout (z : Site) (hz : z ∉ Λ) : M z = plusBox β s a Λ fun ω => sign (ω x) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Frozen.merge_out _ _ hz, sign, ite_true, mul_one]
  have h1 : plusBox β s a Λ (torque β s a x) = s * plusBox β s a Λ (fun ω => sign (ω x)) +
      β * ∑ z ∈ adjacent x, a z * M z := by
    have h2 : torque β s a x = fun ω => s * sign (ω x) +
        ∑ z ∈ adjacent x, (β * a z) * (sign (ω x) * sign (ω z)) := by
      funext ω
      rw [torque, mul_add, Finset.mul_sum, Finset.mul_sum]
      exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun z _ => by ring)
    rw [h2]
    refine (Frozen.average_add _ _ _).trans (congrArg₂ (· + ·) (Frozen.average_mul _ _ _) ?_)
    refine (Frozen.average_sum _ _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => (Frozen.average_mul _ _ _).trans (mul_assoc _ _ _)
  have h3 : ∑ j : ↥Λ, inner β Λ ⟨x, hx⟩ j * (within Λ a j * Mark.signMean (inner β Λ)
      (outer β s Λ a) (word (Pi.single ⟨x, hx⟩ 1 + Pi.single j 1)) (within Λ a)) =
        β * ∑ z ∈ adjacent x with z ∈ Λ, a z * M z := by
    rw [← sum_coupling β Λ x fun z => a z * M z]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M]
    rw [plusBox_pair hx j.property]
    rfl
  have h4 : ∑ z ∈ adjacent x \ Λ, a z * M z =
      (∑ z ∈ adjacent x \ Λ, a z) * plusBox β s a Λ fun ω => sign (ω x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [hout z (Finset.mem_sdiff.mp hz).2]
  have h5 : outer β s Λ a ⟨x, hx⟩ = s + β * ∑ z ∈ adjacent x \ Λ, a z := by
    rw [Finset.mul_sum]
    rfl
  rw [h1, strain, h3, ← plusBox_sign hx, h5,
    ← Finset.sum_filter_add_sum_filter_not (adjacent x) (· ∈ Λ) fun z => a z * M z,
    ← Finset.sdiff_eq_filter, h4]
  ring

/-- The marked kernel divided by the amplitude at its first site. -/
def rise (β s : ℝ) (a : Site → ℝ) (x y : Site) (t : ℝ) : ℝ := kernel β s (update a x t) x y / t

/-- The derivative of the divided kernel. -/
def climb (β s : ℝ) (a : Site → ℝ) (x y : Site) (t : ℝ) : ℝ :=
  (if x = y then 1 else 0) + β * ∑ k ∈ adjacent x, kernel β s (update a x t) k y -
    rise β s a x y t * force β s (update a x t) x

theorem boxKernel_rise (hx : x ∈ Λ) (hy : y ∈ Λ) (β s : ℝ) (a : Site → ℝ) (t : ℝ) :
    boxKernel β s Λ (update a x t) x y = t * (Mark.marked (inner β Λ) (outer β s Λ a)
      (Pi.single ⟨y, hy⟩ 1) ⟨x, hx⟩ (update (within Λ a) ⟨x, hx⟩ t) /
        mass (inner β Λ) (outer β s Λ a) (update (within Λ a) ⟨x, hx⟩ t)) := by
  rw [boxKernel_in β s _ hx hy, outer_update hx, within_update hx, Mark.kernel, update_self,
    mul_div_assoc]

/-- The marked expansion of a box between two positive amplitudes. -/
theorem boxKernel_integral (_ : 0 ≤ β) (_ : ∀ x, 0 ≤ a x) (hx : x ∈ Λ) (hy : y ∈ Λ)
    (hu : 0 < u) (hut : u ≤ t) :
    boxKernel β s Λ (update a x t) x y / t - boxKernel β s Λ (update a x u) x y / u =
      ∫ r in u..t, ((if x = y then 1 else 0) +
        β * ∑ k ∈ adjacent x, boxKernel β s Λ (update a x r) k y -
          boxKernel β s Λ (update a x r) x y / r *
            plusBox β s (update a x r) Λ (torque β s a x)) := by
  let i : ↥Λ := ⟨x, hx⟩
  let j : ↥Λ := ⟨y, hy⟩
  let f (r : ℝ) : ℝ := Mark.marked (inner β Λ) (outer β s Λ a) (Pi.single j 1) i
    (update (within Λ a) i r) / mass (inner β Λ) (outer β s Λ a) (update (within Λ a) i r)
  have hf (r : ℝ) (hr : 0 < r) : boxKernel β s Λ (update a x r) x y / r = f r := by
    rw [boxKernel_rise hx hy, mul_div_cancel_left₀ _ hr.ne']
  have hd (r : ℝ) := hasDerivAt_reading (inner_symm β Λ) (outer β s Λ a) (within Λ a) i j r
  have hcu : Continuous fun r : ℝ => update (within Λ a) i r :=
    continuous_const.update i continuous_id
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  have hcs : Continuous fun r => strain (inner β Λ) (outer β s Λ a) (update (within Λ a) i r) i := by
    have hm (F : (↥Λ → ℤˣ) → ℝ) : Continuous fun r => Mark.signMean (inner β Λ) (outer β s Λ a) F
        (update (within Λ a) i r) :=
      (((Mark.contDiff_signSum (n := 0) F).continuous.comp hcu)).div
        (Mark.continuous_mass.comp hcu) fun r => (mass_pos _).ne'
    exact (continuous_const.mul (hm _)).add (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (((continuous_apply k).comp hcu).mul (hm _)))
  have hc : Continuous fun r => (if i = j then 1 else 0) + ∑ k, inner β Λ i k *
      Mark.kernel (inner β Λ) (outer β s Λ a) (update (within Λ a) i r) k j -
        f r * strain (inner β Λ) (outer β s Λ a) (update (within Λ a) i r) i :=
    (continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul
      ((Mark.continuous_kernel k j).comp hcu))).sub (hcf.mul hcs)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := t)
    (fun r _ => hd r) (hc.intervalIntegrable _ _)
  rw [hf t (hu.trans_le hut), hf u hu]
  refine h1.symm.trans (intervalIntegral.integral_congr fun r hr => ?_)
  rw [uIcc_of_le hut] at hr
  have hr0 : 0 < r := hu.trans_le hr.1
  have hij : (if i = j then (1:ℝ) else 0) = if x = y then 1 else 0 :=
    if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl
  have h2 : ∑ k, inner β Λ i k * Mark.kernel (inner β Λ) (outer β s Λ a)
      (update (within Λ a) i r) k j = β * ∑ k ∈ adjacent x, boxKernel β s Λ (update a x r) k y := by
    have h3 (k : ↥Λ) : Mark.kernel (inner β Λ) (outer β s Λ a) (update (within Λ a) i r) k j =
        boxKernel β s Λ (update a x r) k.val y := by
      rw [boxKernel_in β s _ k.property hy, outer_update hx, within_update hx]
    simp only [h3]
    have h4 := sum_coupling β Λ x fun k => boxKernel β s Λ (update a x r) k y
    refine h4.trans (congrArg (β * ·) (Finset.sum_filter_of_ne fun k _ hk => ?_))
    by_contra hn
    exact hk (boxKernel_out β s _ fun h => hn h.1)
  have h5 : strain (inner β Λ) (outer β s Λ a) (update (within Λ a) i r) i =
      plusBox β s (update a x r) Λ (torque β s a x) := by
    rw [← torque_update β s a x r, ← strain_box hx β s (update a x r), outer_update hx,
      within_update hx]
  simp only [hij, h2, h5, hf r hr0]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
