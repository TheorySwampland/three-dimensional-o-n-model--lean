module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Exit

/-! Constant magnetic windows on a finite cell. A fixed exterior leg reads the same variance loss as the first marked directional moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

def flat (D : Finset I) (i : I) : ℝ := if i ∈ D then 1 else 0

omit [Fintype I] in
theorem flat_nonneg (D : Finset I) : 0 ≤ flat D := fun i => by
  change 0 ≤ flat D i
  unfold flat; split <;> simp

theorem flat_sum (D : Finset I) (f : I → ℝ) : ∑ i, flat D i * f i = ∑ i ∈ D, f i := by
  simp only [flat,ite_mul,one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]

theorem flat_weight (D : Finset I) : ∑ i, flat D i = (D.card:ℝ) := by
  simpa using flat_sum D (fun _ => 1)

theorem spread_flat (q : I → ℝ) (a : I) (D : Finset I) :
    spread g (flat D) q a = row g q a D := flat_sum D _

theorem variance_flat (q : I → ℝ) (D : Finset I) :
    variance g (flat D) q = mag g q D := by
  rw [variance,flat_sum]
  exact Finset.sum_congr rfl fun _ _ => spread_flat ..

theorem family_first (q : I → ℝ) (D : Finset I) : family g (flat D) 1 q = mag g q D :=
  (family_one ..).trans (variance_flat ..)

theorem carry_one (hq : 0 ≤ q) (a : I) (D : Finset I) :
    carry g (flat D) 1 a q / 2 = outer g q a D (fun r => mag g r D) := by
  have he := carry_eq g hq (flat D) 1 a
  rw [flat_sum] at he
  norm_num [family_first] at he
  exact he

theorem erase_eq (hq : 0 ≤ q) (a : I) (D : Finset I) :
    outer g q a D (fun r => mag g q D - mag g r D) =
      row g q a D * mag g q D - carry g (flat D) 1 a q / 2 := by
  rw [carry_one g hq]
  simp only [outer,row,Finset.sum_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [see_sub g hq a i continuous_const (continuous_mag g D),see_const g hq]

omit [DecidableEq I] in
theorem mag_nonneg (q : I → ℝ) (D : Finset I) :
    0 ≤ mag g q D := Finset.sum_nonneg fun _ _ => row_nonneg ..

omit [DecidableEq I] in
theorem mag_mono (h : r ≤ q) (D : Finset I) :
    mag g r D ≤ mag g q D :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => response_mono _ h _ _

omit [DecidableEq I] in
theorem probe_mono (hr : 0 ≤ r) (h : r ≤ q) (D Y : Finset I) :
    probe g r D Y ≤ probe g q D Y :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right (pairResponse_mono _ hr h _ _ _) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
