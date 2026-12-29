module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Dyadic

/-! A fixed fraction of a retained scale inherits a record, allowing
the true inner-wall observable to be truncated in the original heat
normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp

open Critical Critical.Interaction MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Thermal.Bond (Magnetic Vector Observable D D_pos D_antitone width direction)
open Thermal.Bond.Single
open Thermal.Bond.Single.Barrier.Compact (StrongOn Weak Retained Approximation)
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open scoped Topology InnerProductSpace BoundedContinuousFunction

variable {ν : Thermal.Bond.State} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u m : ℕ → ℕ} {Δ ρ K d : ℝ}
    {p : Ultrafilter ℕ} {s t : Spacing} {n : ℕ} {X : ℕ → Observable}
    {v w : Magnetic Q} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

def index (t : Spacing) (n : ℕ) := ⌊t.val*(n:ℝ)⌋₊

theorem late {l : Filter ℕ} (t : Spacing) (ht : Tendsto u l atTop) :
    Tendsto (fun i => index t (u i)) l atTop :=
  tendsto_nat_floor_atTop.comp
    (((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht).const_mul_atTop t.property)

theorem radius_le (t : Spacing) (n : ℕ) : width 1 (index t n) ≤ width t.val n := by
  have hp : 0 < t.val := t.property
  unfold width index
  rw [one_mul]
  exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by norm_num)

def price (t : Spacing) (ρ K : ℝ) := K * (2/t.val)^ρ

theorem price_pos (t : Spacing) (ρ : ℝ) (hK : 0 < K) :
    0 < price t ρ K :=
  mul_pos hK (Real.rpow_pos_of_pos (div_pos zero_lt_two t.property) _)

private theorem common (ht : t.val ≤ 1) (hn : 4 ≤ index t n) :
    let R := width 1 n
    let r := width 1 (index t n)
    1 ≤ r ∧ r ≤ R ∧ R ≤ 2/t.val*r := by
  let R := width 1 n
  let r := width 1 (index t n)
  have ht' : 0 < t.val := t.property
  have hr : 1 ≤ r := by
    have h₁ : (4:ℝ) ≤ index t n := by exact_mod_cast hn
    unfold r width
    linarith only [h₁]
  have hu : r ≤ R := (radius_le t n).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)) (by norm_num))
  have hs : R ≤ 2/t.val*r := by
    have hv : t.val*(n:ℝ) < (index t n:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_mul_eq_mul_div,le_div_iff₀ ht']
    unfold R r width at *
    linarith only [hv,hr]
  exact ⟨hr,hu,hs⟩

theorem retained (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hK : 0 < K) (ht : t.val ≤ 1) (hn : 4 ≤ index t n) (hh : Retained ν ρ K n) :
    Retained ν ρ (price t ρ K) (index t n) := by
  let R := width 1 n
  let r := width 1 (index t n)
  have ht' : 0 < t.val := t.property
  obtain ⟨hr,hu,hs⟩ := common ht hn
  change 1 ≤ r at hr
  change r ≤ R at hu
  change R ≤ 2/t.val*r at hs
  have h₁ : K * R^ρ * D ν R ≤ price t ρ K * r^ρ * D ν r := by
    have hw := Real.rpow_le_rpow (zero_lt_one.trans_le (hr.trans hu)).le hs hρ.le
    rw [Real.mul_rpow (by positivity) (zero_le_one.trans hr)] at hw
    rw [price,mul_assoc K ((2/t.val)^ρ) (r^ρ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw hK.le) (D_antitone hν hu)
      (D_pos hν R).le (mul_nonneg hK.le ((Real.rpow_nonneg (zero_le_one.trans (hr.trans hu)) _).trans hw))
  exact ⟨hh.1.trans h₁,fun v hv hv' => (hh.2 v hv (hv'.trans hu)).trans h₁⟩

def ratio (ν : Thermal.Bond.State) (t : Spacing) (n : ℕ) :=
  D ν (width 1 (index t n)) / D ν (width 1 n)

theorem ratio_pos (hν : IsFreeBoundaryState betaChi ν) (t : Spacing) (n : ℕ) :
    0 < ratio ν t n :=
  div_pos (D_pos hν _) (D_pos hν _)

theorem ratio_bound (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 < ρ)
    (hK : 0 < K) (ht : t.val ≤ 1) (hn : 4 ≤ index t n) (hh : Retained ν ρ K n) :
    ratio ν t n ≤ price t ρ K := by
  let R := width 1 n
  let r := width 1 (index t n)
  have ht' : 0 < t.val := t.property
  obtain ⟨hr,hu,hs⟩ := common ht hn
  change 1 ≤ r at hr
  change r ≤ R at hu
  change R ≤ 2/t.val*r at hs
  have hw := Real.rpow_le_rpow (zero_lt_one.trans_le (hr.trans hu)).le hs hρ.le
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hr)] at hw
  change D ν r / D ν R ≤ _
  rw [div_le_iff₀ (D_pos hν _)]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) ρ)
  refine (hh.2 r hr hu).trans ?_
  rw [price,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (D_pos hν _).le
  exact (mul_le_mul_of_nonneg_left hw hK.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Sharp
end
