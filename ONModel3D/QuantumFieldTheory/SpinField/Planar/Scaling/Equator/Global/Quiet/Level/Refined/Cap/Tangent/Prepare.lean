module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Head
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescale the rate to unit logarithmic cost and apply the actual finite slit estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent


open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Corner.Mix (Admissible Together)
open Cap.Local (Ladder response)
open Cap.Window (head front rear)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y z w Ω : H} {P Q R B : VonNeumannAlgebra H} {t s b i o : ℝ}
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {c : ℂ}

local notation "Rate" => Corner.Approx.Rate

theorem prepare (h : Rate P x Ω) : ∃ D : ℝ, 0 ≤ D ∧ Prepares P Ω x D := by
  obtain ⟨C,hC,h⟩ := h
  let A := C+1
  have ha : 1 ≤ A := le_add_of_nonneg_left hC.le
  have hp := zero_lt_one.trans_le ha
  let D := 2*A*(C+‖x‖)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hd,fun n hn => ?_⟩
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := zero_lt_one.trans_le hn'
  have h₁ := log_nonneg hn'
  by_cases he : (n:ℝ) < 2*A
  · refine ⟨0,zero_mem _,by rw [norm_zero]; exact (exp_pos _).le,?_⟩
    rw [_root_.zero_apply,sub_zero,le_div_iff₀ h₀,mul_comm]
    exact (mul_le_mul he.le (le_add_of_nonneg_left hC.le) (norm_nonneg _)
      (by positivity : 0 ≤ 2*A)).trans (le_mul_of_one_le_right hd (le_add_of_nonneg_right h₁))
  let k := ⌊(n:ℝ)/A⌋₊
  have hk : (n:ℝ) < ((k:ℝ)+1)*A :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hl : (k:ℝ)*A ≤ n := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hv : 1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [not_lt.mp he,hk]
  have hu := zero_lt_one.trans_le hv
  have hw := (le_mul_of_one_le_right hu.le ha).trans hl
  have hm : (n:ℝ) ≤ 2*A*k := by
    linarith only [hk,le_mul_of_one_le_right hp.le hv]
  obtain ⟨Y,hY,hy,hx⟩ := h k (by exact_mod_cast hv)
  refine ⟨Y,hY,hy.trans (exp_le_exp.mpr ?_),hx.trans ?_⟩
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one : (0:ℝ) ≤ 1)) hu.le).trans hl
  rw [div_le_div_iff₀ hu h₀]
  refine (mul_le_mul (mul_le_mul (le_add_of_nonneg_right (norm_nonneg x))
    (add_le_add le_rfl (log_le_log hu hw)) (by linarith only [log_nonneg hv]) (by positivity))
    hm h₀.le (by positivity)).trans_eq ?_
  unfold D
  ring

variable [TopologicalSpace.SeparableSpace H]
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

theorem finite (m : Seamless M₀) (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (hs : 0 < s) (hi : 0 < i) (ho : i < o) (h : Rate (W (ball c o)) x G.vacuum) :
    Form.Measured (W (ball c i)) (W (ball c o)).commutant x := by
  intro hx
  have hz := norm_direction hx
  obtain ⟨D,hD,hd⟩ := prepare (smul h (‖x‖:ℂ)⁻¹)
  have h₀ : Passage.Stream (W (ball c o)) G.vacuum (fun _ => direction x) (direction x) D :=
    ⟨hz,fun _ => hz,hD,tendsto_const_nhds,hd,fun _ => hd⟩
  exact (Passage.placed_disk m hc hr hs c hi ho h₀).finite

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Tangent
end
