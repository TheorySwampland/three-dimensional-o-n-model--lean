module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Funded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Restriction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Price the marked activation on the smaller auxiliary disk chosen for its actual diameter. -/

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

open Translation.Packet (grid seedRegister firstRegister remaining)
open Attach (starts)
open Reflect.Readout (Reads)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : Tilt A} {F : Test A} {g f : Finset Site → ℂ}

open Translation.Packet (capacity)
variable {κ C : ℝ} {G L : ℂ → Finset Site → ℂ}

variable {cost : Finset Site → ℝ}
    {h : Program m H U N Z M F G L w s κ C B c}

variable {T : ℕ → Tilt A} {K η ρ : ℝ} {a i : ℕ}

open Packet (price recover_mean finite_disk)
variable {x : Family A}

theorem PaidAt.bound (hp : PaidAt m H x Z N p s B c)
    (g : Geometry m H r u δ) (hs : 0 < s) (hB : 1 ≤ B) (hc : 0 < c)
    (hc' : c ≤ Real.log 2 / 4)
    (hn : 8*n ≤ N) (hm : M ⊆ Translation.window n) (hw : M.card ≤ p)
    (hv : ∃ v, M ⊆ StatisticalMechanics.move v (Translation.window a))
    (hf : Reads M F) {z : ℂ} (hz : z ∈ ball 0 (s/2)) :
    ‖Z.mean ∅ F z‖ ≤ B*exp (B*(s/2)) * exp (B*‖z‖*(a+2:ℝ)) := by
  let ρ := ‖z‖ + (s/2)/(a+1:ℝ)
  have ht : ‖z‖ < s/2 := by simpa using hz
  have hh : ρ ≤ s := by
    unfold ρ
    have hu : s/2/(a+1:ℝ) ≤ s/2 :=
      div_le_self (by positivity) (by simp)
    linarith only [ht,hu]
  have hρ : ‖z‖ < ρ := lt_add_of_pos_right _ (by positivity)
  have hn' : 0 < ρ := (norm_nonneg _).trans_lt hρ
  obtain ⟨U,ω,κ,C,_,hD⟩ := hp n hn M hm hw a hv F hf ρ hn' hh
  have he := ((hD.cut g hc.le hc' (zero_le_one.trans hB) (le_refl N)).bound
    hB hc (show z ∈ ball (0:ℂ) ρ by simpa using hρ)).1
  rw [recover_mean Z F B ρ a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < Packet.price B ρ a from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left he (by unfold Packet.price; positivity)).trans_eq ?_
  rw [Packet.price,mul_left_comm,← Real.exp_add,mul_assoc B (exp _),← Real.exp_add]
  have hhρ : ρ*((a:ℝ)+1) = ‖z‖*((a:ℝ)+1)+s/2 := by
    unfold ρ
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc B ρ,hhρ,Nat.cast_zero]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
