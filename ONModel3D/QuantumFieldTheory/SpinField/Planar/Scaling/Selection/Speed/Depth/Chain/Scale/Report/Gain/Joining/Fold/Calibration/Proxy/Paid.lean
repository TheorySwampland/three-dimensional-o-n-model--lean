module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Proxy.Reading
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the paid quotient for a test on its intrinsic support and a disk adapted to the diameter of the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy

open Reference Finset Filter Metric
open Acceleration.Register
open Packet (capacity grid seedRegister)
open Reflect.Readout (Reads)
open Normalize (Represents Restores numerator)
open Real (exp)
open scoped Classical Topology

variable {m j n N k p ℓ a : ℕ} {H r u δ s B c v κ C y ρ : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M W : Finset Site} {w : ℕ → Finset Site → ℂ}
    {A : Type} [MeasurableSpace A]
    {Z : Tilt A} {g f : Finset Site → ℂ} {F : Test A}
    {G L : ℂ → Finset Site → ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Normalize (total total_regular)

open Translation.Packet (scaled)
variable {T : ℕ → Tilt A} {x : MarkedTable A}
    {D : ℕ → ℂ → Finset Site → ℂ} {i K N' : ℕ} {γ E : ℝ}

def PaidAt (m : ℕ) (H : ℝ) (x : MarkedTable A) (Z : Tilt A) (G : ℂ → Finset Site → ℂ)
    (N p : ℕ) (s B c : ℝ) :=
  ∀ n : ℕ, 8*n ≤ N → ∀ M ⊆ Translation.window n, M.card ≤ p →
    ∀ a, (∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a)) →
    ∀ F : Test A, Reads M F → ∀ ρ : ℝ, 0 < ρ → ρ ≤ s →
      ∃ (U : ℕ → Finset Site) (d : ℕ), N ≤ d ∧ Packet.Interior m N U ∧
        Ratio m H U d Z M G (x N M (Translation.Packet.scaled B ρ a F)) ρ B c

def Funded (m : ℕ) (H : ℝ) (x : MarkedTable A) (T : ℕ → Tilt A)
    (D : ℕ → ℂ → Finset Site → ℂ) (s : ℝ) :=
  ∀ p : ℕ, ∃ B c : ℝ, 1 ≤ B ∧ 0 < c ∧ c ≤ Real.log 2/4 ∧
    ∀ᶠ N : ℕ in atTop, PaidAt m H x (T N) (D N) N p s B c

variable (h : PaidAt m H x (T N) (D N) N p s B c)
    (hn : 8*n ≤ N) (hm : M ⊆ Translation.window n) (hp : M.card ≤ p)
    (hv : ∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a))
    (hf : Reads M F)

include h hn hm hp hv hf

theorem PaidAt.picked (hρ : 0 < ρ) (hρ' : ρ ≤ s) :
    ∃ (U : ℕ → Finset Site) (d : ℕ), N ≤ d ∧ Packet.Interior m N U ∧
      Ratio m H U d (T N) (least F) (D N) (x N (least F) (Translation.Packet.scaled B ρ a F)) ρ B c := by
  have ht := least_subset hf
  obtain ⟨v,hv⟩ := hv
  exact h n hn _ (ht.trans hm) ((card_le_card ht).trans hp)
    a ⟨v,ht.trans hv⟩ F (least_reads hf) ρ hρ hρ'

theorem PaidAt.regular (g : Geometry m H r u δ) (hs : 0 < s) (hc : 0 < c)
    (hx : Scales x) : DifferentiableOn ℂ (reading T D x N F) (ball 0 s) := by
  obtain ⟨_,_,_,_,ha⟩ := h.picked hn hm hp hv hf hs le_rfl
  rw [hx.recover T D N F B s a]
  exact (ha.regular g hc.le).const_mul _

theorem PaidAt.bound (g : Geometry m H r u δ) (hs : 0 < s) (hB : 1 ≤ B)
    (hc : 0 < c) (hc' : c ≤ Real.log 2/4) (hx : Scales x)
    {z : ℂ} (hz : z ∈ ball 0 (s/2)) :
    ‖reading T D x N F z‖ ≤ B*exp (B*(s/2)) * exp (B*‖z‖*(a+2:ℝ)) := by
  let ρ := ‖z‖ + (s/2)/(a+1:ℝ)
  have ht : ‖z‖ < s/2 := by simpa using hz
  have hh : ρ ≤ s := by
    have hu : s/2/(a+1:ℝ) ≤ s/2 := div_le_self (by positivity) (by simp)
    unfold ρ
    linarith only [ht,hu]
  have hρ : ‖z‖ < ρ := lt_add_of_pos_right _ (by positivity)
  have hn' := (norm_nonneg _).trans_lt hρ
  obtain ⟨_,_,_,_,ha⟩ := h.picked hn hm hp hv hf hn' hh
  have he := ha.bound g hn' hc.le hc' (zero_le_one.trans hB) (mem_ball_zero_iff.mpr hρ)
  have hprice : 0 < Translation.Packet.price B ρ a := Real.exp_pos _
  rw [hx.recover T D N F B ρ a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hprice]
  refine (mul_le_mul_of_nonneg_left he hprice.le).trans_eq ?_
  rw [Translation.Packet.price,mul_left_comm,← Real.exp_add,mul_assoc B (exp _),← Real.exp_add]
  have hhρ : ρ*((a:ℝ)+1) = ‖z‖*((a:ℝ)+1)+s/2 := by
    unfold ρ
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc B ρ,hhρ]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Proxy
end
