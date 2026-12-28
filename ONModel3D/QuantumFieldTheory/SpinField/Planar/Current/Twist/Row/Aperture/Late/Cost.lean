module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Row

/-! After the endpoint comparison, the number of cells exactly offsets the
volume in the small clock. No uniform lower bound on the charge is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Scaling.Record.Contact (Annulus)
open Scaling.Record
open Chosen (graph ends mark Law)
open scoped ENNReal Classical

open Qualification (amplitude amplitude_pos)
open Contact (region window grid clock)
variable {V : Annulus} {B N i j : ℕ} {ν : Law} {C p A K : ℝ}

def overhead (V : Annulus) (C : ℝ) := (3 * ((↑(V.C+2:ℕ):ℝ)+1))^3 * C

theorem incident_charge (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hi : i ≤ j) (hs : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (h : ∀ z : Site, ENNReal.ofReal (Contact.unit ν j) *
      (∑ e ∈ Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z, Cover.hit N i z e) *
        ENNReal.ofReal (amplitude ν (2^i)) ≤ ENNReal.ofReal (C * amplitude ν (2^j))) :
    ENNReal.ofReal (Contact.unit ν j) * incident V N i j * ENNReal.ofReal (clock ν i) ≤
      ENNReal.ofReal (overhead V C * clock ν j) := by
  have ht : ENNReal.ofReal (Contact.unit ν j) * incident V N i j *
      ENNReal.ofReal (amplitude ν (2^i)) ≤
      (grid (V.C+2) i j).card * ENNReal.ofReal (C * amplitude ν (2^j)) := by
    refine (mul_le_mul_left (mul_le_mul_right (incident_le hi hs N) _) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul,← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ => h z
  rw [clock,ENNReal.ofReal_mul (by positivity),mul_comm (ENNReal.ofReal (((2:ℝ)^i)^3)),
    ← mul_assoc]
  refine (mul_le_mul_left ht _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_pos hC (amplitude_pos hν _)).le)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Contact.grid_card _ hi)
    (mul_pos hC (amplitude_pos hν _)).le) (by positivity)).trans_eq ?_
  unfold overhead clock
  field_simp

theorem incident_bound (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (ht : Contact.TimeBound ν B K)
    (hm : 20 ≤ V.a * 2^V.L) :
    ∃ D : ℝ, 0 < D ∧ ∃ L : ℕ, ∀ i j : ℕ, i+L ≤ j → ∀ᶠ N in atTop,
      ENNReal.ofReal (Contact.unit ν j) * incident V N i j * ENNReal.ofReal (clock ν i) ≤
        ENNReal.ofReal (D * clock ν j) := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨C,hC,L,hl⟩ := Cover.hit_bound hν hp hA hg hB hK ht (V.a/4) (V.A+V.a)
    (by positivity)
  refine ⟨overhead V C,by unfold overhead; positivity,L+V.L,fun i j hi => ?_⟩
  have hs := Contact.space hm (by omega : i+V.L ≤ j)
  push_cast at hs
  have hs' : (2:ℝ)^i ≤ V.a/4 * 2^j := by
    linarith only [hs,show (0:ℝ) ≤ 2^i by positivity]
  filter_upwards [hl i j (by omega)] with N hN
  exact incident_charge hν hC (by omega) hs' hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
