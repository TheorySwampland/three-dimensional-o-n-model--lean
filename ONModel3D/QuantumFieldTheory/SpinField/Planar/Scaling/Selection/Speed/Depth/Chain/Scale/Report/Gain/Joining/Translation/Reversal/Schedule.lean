module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Program
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One price per occupied component, shared by marked and unmarked readings at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

def feeAt (L D₀ : ℝ) (j : ℕ) (X : Finset Site) : ℂ :=
  ↑(L*(1/4)^j*D₀^(X.card-1) : ℝ)

def lastCost (L D₀ : ℝ) (N : ℕ) (t : ℂ) (X : Finset Site) :=
  ‖Packet.weight (feeAt L D₀ (N+1)) t X‖

def tariff (m : ℕ) (H L κ : ℝ) := max (allowance m H * L) (exp 2 * κ)

structure Cheap (H L D₀ a s : ℝ) : Prop where
  unit : 0 < L
  extra : 0 < D₀
  count : constant H * exp (3-a) ≤ 1/2
  site : D₀*s*exp a ≤ 1
  volume : degree H * (2*(fee H 3*(L*s))) ≤ 1

theorem feeAt_ne (h : Cheap H L D₀ a s) (j : ℕ) (X : Finset Site) : feeAt L D₀ j X ≠ 0 := by
  have hL := h.unit
  have hd := h.extra
  unfold feeAt
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem Cheap.count_two (h : Cheap H L D₀ a s) : constant H * exp (2-a) ≤ 1/2 := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (zero_le_one.trans (Precision.Count.one_le_constant _))) h.count
  gcongr; norm_num

theorem Cheap.support (h : Cheap H L D₀ a s) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ s)
    (j : ℕ) (X : Finset Site) :
    ‖feeAt L D₀ j X‖ * ρ^(X.card-1) * exp (a*(X.card-1:ℕ)) ≤ L*(1/4)^j := by
  have hL := h.unit
  have hd := h.extra
  have he : D₀*ρ*exp a ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ' hd.le) (Real.exp_pos _).le).trans h.site
  rw [feeAt,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),mul_comm a,
    Real.exp_natCast_mul,mul_assoc (L*(1/4)^j),mul_assoc (L*(1/4)^j),← mul_pow,← mul_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) he)

theorem Cheap.prices (h : Cheap H L D₀ a s) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ s) :
    Packet.Prices m H U N (feeAt L D₀) ρ (tariff m H L κ) := by
  have hL := h.unit
  refine ⟨feeAt_ne h,fun j _ _ => ⟨a,L*(1/4)^j,by positivity,h.count_two,
    fun X _ => h.support hρ hρ' j X,?_⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
