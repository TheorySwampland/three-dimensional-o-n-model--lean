module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! The low part of a test is controlled by finitely many real
coordinates of its stationary readings. At a fixed depth those readings
do not see a translation inside the terminal cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {T : ℝ} {k p : ℕ}

private theorem amount_scalar (hp : 2 ≤ p) (c : R) (x : Test) :
    amount v M k p (c • x) ≤ ((Jet.box (Fin r) M).card *
      ∑ e ∈ Jet.box (Fin r) M, |coeff e c|) * amount v M k p x := by
  let D := Jet.box (Fin r) M
  let f (e : Fin r →₀ ℕ) := |coeff e c|
  let g (e : Fin r →₀ ℕ) := Meet.Reading.Orbit.Moment.size v.fixed k p (term e x).val
  have hg (e) : 0 ≤ g e := Meet.Reading.Orbit.Moment.size_nonneg ..
  have h (d) (hd : d ∈ D) : Meet.Reading.Orbit.Moment.size v.fixed k p (term d (c • x)).val ≤
      (∑ e ∈ D, f e) * ∑ e ∈ D, g e := by
    rw [term_smul]
    refine (Band.Path.size_sum _ _ k hp).trans ?_
    rw [sum_mul_sum,← sum_product']
    refine (sum_le_sum fun e _ => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (f := fun e : (Fin r →₀ ℕ) × (Fin r →₀ ℕ) => f e.1 * g e.2) (fun e he => ?_)
      fun e _ _ => mul_nonneg (abs_nonneg _) (hg _))
    · exact (Letter.Period.Local.Control.size_smul ..).le
    · have hs := HasAntidiagonal.mem_antidiagonal.mp he
      exact mem_product.mpr ⟨Letter.Period.Mark.Slice.box_down hd (le_self_add.trans_eq hs),
        Letter.Period.Mark.Slice.box_down hd (le_add_self.trans_eq hs)⟩
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  rfl

private theorem amount_total (hp : 2 ≤ p) {I : Type*} (J : Finset I) (f : I → Test) :
    amount v M k p (∑ i ∈ J, f i) ≤ ∑ i ∈ J, amount v M k p (f i) := by
  refine Finset.le_sum_of_subadditive (amount v M k p) ?_ (Product.amount_add v M k hp) _ _
  simp only [amount,map_zero,Band.Path.size_zero,sum_const_zero,le_refl]

def lowSize (V : Spectrum s T) (x : Test) : ℝ :=
  ∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e, ∑ c ∈ Jet.box (Fin r) M,
    |Product.coordinate a M c (V.entry a M i x)|

theorem lowSize_nonneg (V : Spectrum s T) (x : Test) : 0 ≤ lowSize a M V x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

private theorem low_agrees (V : Spectrum s T) (x : Test) :
    Product.Agrees a M (V.low x) (∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e,
      (Product.exists_section a M).choose (V.entry a M i x) • (V.layer e).column i) := by
  intro J
  rw [V.low_apply]
  simp only [map_sum,evaluate_smul,map_mul]
  refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
  rw [(Product.exists_section a M).choose_spec]
  rfl

theorem low_amount (V : Spectrum s T) (hs : ShiftedTail v) (k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ x : Test,
      amount v M k p (Product.representative a M (V.low x)) ≤ C*lowSize a M V x := by
  obtain ⟨_,l,j,hj,C₀,hC₀,h₀⟩ := Product.representative_power a M V hs k hp
  let K := ∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e,
    amount v M l j ((V.layer e).column i)
  let N : ℝ := (Jet.box (Fin r) M).card
  have hK : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => amount_nonneg ..
  refine ⟨C₀*(N*K),by positivity,fun x => ?_⟩
  rw [Product.representative_congr a M (low_agrees a M V x)]
  have h := h₀ 0 (∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e,
      (Product.exists_section a M).choose (V.entry a M i x) • (V.layer e).column i)
  rw [pow_zero,one_apply_eq_self,pow_zero,mul_one] at h
  refine h.trans ((mul_le_mul_of_nonneg_left ?_ hC₀).trans_eq (mul_assoc ..).symm)
  refine (amount_total M hj _ _).trans ?_
  rw [lowSize,mul_sum]
  refine sum_le_sum fun e he => (amount_total M hj _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => (amount_scalar M hj _ _).trans ?_
  have hi : amount v M l j ((V.layer e).column i) ≤ K :=
    (single_le_sum (f := fun i => amount v M l j ((V.layer e).column i))
      (fun _ _ => amount_nonneg ..) (mem_univ i)).trans
      (single_le_sum (f := fun e => ∑ i : Band.EnergyIndex v T e,
        amount v M l j ((V.layer e).column i))
        (fun _ _ => sum_nonneg fun _ _ => amount_nonneg ..) he)
  refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq ?_
  rw [mul_right_comm]
  rfl

theorem lowSize_shift (V : Spectrum s T) :
    ∃ k p : ℕ, 2 ≤ p ∧ ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (x : Test) (c : Site), c ∈ box (radius m n) →
      lowSize a M V (((posterior s)^n) (linear (S c) x)) ≤
        C*amount v M k p (Product.representative a M (((posterior s)^n) x)) := by
  choose k p hp C hC h using fun (e : ℝ) (i : Band.EnergyIndex v T e) (c : Fin r →₀ ℕ) =>
    V.restore a M i (Product.coordinate a M c)
  have hG : Band.Path.Priced v M (fun y : Test => ∑ e ∈ Band.levels v T, ∑ i : Band.EnergyIndex v T e,
      ∑ c ∈ Jet.box (Fin r) M, C e i c * amount v M (k e i c) (p e i c) y) :=
    Band.Path.Priced.sum fun e _ => Band.Path.Priced.sum fun i _ => Band.Path.Priced.sum fun c _ =>
      ⟨k e i c,p e i c,hp e i c,C e i c,hC e i c,fun _ => le_rfl⟩
  obtain ⟨k₀,p₀,hp₀,C₀,hC₀,hb⟩ := hG
  refine ⟨k₀,p₀,hp₀,C₀,hC₀,fun n x c hc => (?_ : _ ≤ _).trans (hb _)⟩
  refine sum_le_sum fun e _ => sum_le_sum fun i _ => sum_le_sum fun d _ => ?_
  have hc' : -c ∈ box (radius m n) := by
    rw [mem_box_norm,norm_neg]
    exact mem_box_norm.mp hc
  have he := h e i d n (linear (S c) x) (-c) hc'
  have hz (y : Test) : linear (S 0) y = y := by
    rw [Meet.Restart.Layer.shiftMap_zero]
    exact Series.ext fun _ => rfl
  rwa [Product.shift_add_apply,neg_add_cancel,hz] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
