module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Rounded
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp.Rounded
import Mathlib.Tactic.Ring

/-! A rounded fraction of a moving record inherits its history with
a controlled change of the reference norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp

open Critical MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Thermal.Bond (Observable width)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Read.Sharp (index price)

variable {ν : Thermal.Bond.State} {ρ K M : ℝ} {r n : ℕ} {t : Spacing} {X : Observable}

theorem antitone (hν : IsFreeBoundaryState betaChi ν) (X : Observable) :
    Antitone (DX ν X) := by
  intro a b hab
  simpa only [DX,zero_smul,sub_zero] using predicted_error hν hab X X 0

theorem rounded (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hM : 0 < M) (ht : t.val ≤ 1) (hn : 4 ≤ index t n)
    (ha : Active ν ρ K M r n X) :
    Active ν ρ K (price t ρ M) r (index t n) X := by
  let R := width 1 n
  let R' := width 1 (index t n)
  obtain ⟨hr,hu,hs⟩ := Read.Sharp.common ht hn
  have hpow := Real.rpow_le_rpow (zero_le_one.trans (hr.trans hu)) hs hρ.le
  rw [Real.mul_rpow (div_nonneg (by norm_num) t.property.le) (zero_le_one.trans hr)] at hpow
  have h : M * R^ρ * DX ν X R ≤ price t ρ M * R'^ρ * DX ν X R' := by
    rw [price,show M*(2/t.val)^ρ*R'^ρ = M*((2/t.val)^ρ*R'^ρ) from mul_assoc ..]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hM.le) (antitone hν X hu)
      (norm_nonneg _) (mul_nonneg hM.le ((Real.rpow_nonneg (zero_le_one.trans (hr.trans hu)) _).trans hpow))
  exact ⟨ha.localize,ha.envelope,ha.base.trans h,
    fun a h₁ h₂ => (ha.retain a h₁ (h₂.trans hu)).trans h⟩

theorem rounded_mesh {l : Filter ℕ} {u r : ℕ → ℕ} (t : Spacing)
    (hm : ∀ L : ℕ, ∀ᶠ i in l, L*r i ≤ u i) :
    ∀ L : ℕ, ∀ᶠ i in l, L*r i ≤ index t (u i) := by
  intro L
  obtain ⟨N,hN⟩ := exists_nat_gt ((L:ℝ)/t.val)
  have hL : (L:ℝ) ≤ t.val * (N:ℝ) := by
    rw [mul_comm]
    exact le_of_lt ((div_lt_iff₀ t.property).mp hN)
  filter_upwards [hm N] with i hi
  unfold index
  apply Nat.le_floor
  push_cast
  have hi' : (N:ℝ)*r i ≤ u i := by exact_mod_cast hi
  exact (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)).trans
    ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left hi' t.property.le))

def ratio (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) (X : Observable) : ℝ :=
  DX ν X (width 1 (index t n)) / DX ν X (width 1 n)

theorem ratio_nonneg (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) (X : Observable) :
    0 ≤ ratio ν t n X := div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem ratio_bound (hρ : 0 < ρ) (hK : 0 < K) (hM : 0 < M) (ht : t.val ≤ 1)
    (hn : 4 ≤ index t n) (hr : 0 < r) (hroom : (r:ℝ) ≤ width 1 (index t n))
    (ha : Active ν ρ K M r n X) :
    ratio ν t n X ≤ price t ρ M := by
  let R := width 1 n
  let R' := width 1 (index t n)
  obtain ⟨h₁,hu,hs⟩ := Read.Sharp.common ht hn
  have hw := Real.rpow_le_rpow (zero_le_one.trans (h₁.trans hu)) hs hρ.le
  rw [Real.mul_rpow (div_nonneg (by norm_num) t.property.le) (zero_le_one.trans h₁)] at hw
  change DX ν X R' / DX ν X R ≤ _
  rw [div_le_iff₀ (ha.pos hK hM hr)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) ρ)
  refine (ha.retain _ hroom hu).trans ?_
  rw [price,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hw hM.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp
end
