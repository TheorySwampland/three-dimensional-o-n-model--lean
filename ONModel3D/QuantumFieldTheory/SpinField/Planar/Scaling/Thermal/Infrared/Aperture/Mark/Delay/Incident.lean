module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Cost

/-! Pay only cells hit by the actual path. The number of cells
cancels the volume part of the small clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (Annulus)
open scoped ENNReal Classical

variable (τ : Length.Band)
local notation "ν" => XY.freeState τ


open Contact (region window grid clock)
open Qualification (amplitude)
open Current.Twist.Row.Aperture.Late (cell cell_site cell_sum cell_box cell_end overhead)
variable {V : Annulus} {N i j : ℕ} {C : ℝ}

def incident (V : Annulus) (N i j : ℕ) :=
  ∑ e ∈ window j, ∑ z ∈ grid (V.C+2) i j, touches τ N e (cell V i j e z)

theorem one_price (d : ℝ≥0∞) (r H : ℝ) (hi : i ≤ j) (hN : (V.C+2)*2^j ≤ N) :
    d * oneWay τ V N j r H ≤ 2 * (d^2 * incident τ V N i j + 2 * pairs τ N V i j r H) := by
  have hs (e : Site × Site) (z : Site) : cell V i j e z ⊆ box N :=
    fun _ hx => Current.Twist.Row.Aperture.Chosen.box_in hN (cell_site hx)
  unfold oneWay
  simp only [← cell_sum hi V]
  simp only [incident,pairs,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z _ => ?_
  simpa only [Finset.mul_sum] using price τ d r H N e _ (hs e z)

theorem incident_le (hi : i ≤ j) (hs : (2:ℝ)^i ≤ V.a/4 * 2^j) (N : ℕ) :
    incident τ V N i j ≤ ∑ z ∈ grid (V.C+2) i j,
      ∑ e ∈ Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z, hit τ N i z e := by
  rw [incident,Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  have h : Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z ⊆ window j := Finset.filter_subset ..
  rw [← Finset.sum_subset h (f := fun e => touches τ N e (cell V i j e z))]
  · refine Finset.sum_le_sum fun e _ => tsum_le_tsum fun w => ?_
    split
    · rename_i hw
      obtain ⟨p,hp,ha⟩ := hw
      rw [ite_eq_left (show ∃ a ∈ w, a.val-z ∈ box (2^i) from ⟨p,hp,cell_box hi ha⟩)]
    exact zero_le
  intro e _ he
  have hz : cell V i j e z = ∅ := Finset.eq_empty_of_forall_notMem fun _ hx =>
    he (cell_end hi hs hx)
  simp [touches,hz]

theorem incident_charge (hC : 0 < C)
    (hi : i ≤ j) (hs : (2:ℝ)^i ≤ V.a/4 * 2^j)
    (h : ∀ z : Site, ENNReal.ofReal (Contact.unit ν j) *
      (∑ e ∈ Scaling.Thermal.Length.ends (V.a/4) (V.A+V.a) j z, hit τ N i z e) *
        ENNReal.ofReal (amplitude ν (2^i)) ≤ ENNReal.ofReal (C * amplitude ν (2^j))) :
    ENNReal.ofReal (Contact.unit ν j) * incident τ V N i j * ENNReal.ofReal (clock ν i) ≤
      ENNReal.ofReal (overhead V C * clock ν j) := by
  have ht : ENNReal.ofReal (Contact.unit ν j) * incident τ V N i j *
      ENNReal.ofReal (amplitude ν (2^i)) ≤
      (grid (V.C+2) i j).card * ENNReal.ofReal (C * amplitude ν (2^j)) := by
    refine (mul_le_mul_left (mul_le_mul_right (incident_le τ hi hs N) _) _).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul,← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun z _ => h z
  rw [clock,ENNReal.ofReal_mul (by positivity),mul_comm (ENNReal.ofReal (((2:ℝ)^i)^3)),
    ← mul_assoc]
  refine (mul_le_mul_left ht _).trans ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (mul_pos hC ((Length.Return.Active.band τ).amplitude_pos _)).le)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Contact.grid_card _ hi)
    (mul_pos hC ((Length.Return.Active.band τ).amplitude_pos _)).le) (by positivity)).trans_eq ?_
  unfold overhead clock
  field_simp

theorem incident_bound (h : Bounds) (hm : 20 ≤ V.a * 2^V.L) :
    ∃ D : ℝ, 0 < D ∧ ∃ L : ℕ, ∀ τ : Length.Band, ∀ i j : ℕ, i+L ≤ j →
      (2:ℝ)^j * m τ ≤ 1 → ∀ᶠ N in atTop,
      ENNReal.ofReal (Contact.unit (XY.freeState τ) j) * incident τ V N i j *
        ENNReal.ofReal (clock (XY.freeState τ) i) ≤ ENNReal.ofReal (D * clock (XY.freeState τ) j) := by
  have ha := pos_of_mul_pos_left (zero_lt_one.trans_le V.room) (by positivity)
  obtain ⟨C,hC,L,hl⟩ := hit_bound h (V.a/4) (V.A+V.a) (by positivity)
  refine ⟨overhead V C,by unfold overhead; positivity,L+V.L,fun b i j hi hw => ?_⟩
  have hs := Contact.space hm (by omega : i+V.L ≤ j)
  push_cast at hs
  have hs' : (2:ℝ)^i ≤ V.a/4 * 2^j := by
    linarith only [hs,show (0:ℝ) ≤ 2^i by positivity]
  filter_upwards [hl b i j (by omega) hw] with N hN
  exact incident_charge b hC (by omega) hs' hN

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Delay
end
