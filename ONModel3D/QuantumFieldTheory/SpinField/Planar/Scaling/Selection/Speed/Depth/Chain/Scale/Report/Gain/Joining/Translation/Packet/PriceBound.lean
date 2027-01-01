module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Funded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Adjust the disk radius to the evaluation point so the diameter price survives with a linear dependence on the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

theorem PaidAt.bound [MeasurableSingletonClass A] (hp : PaidAt m H Z N p s B c)
    (g : Geometry m H r u δ) (hs : 0 < s) (hB : 1 ≤ B) (hc : 0 < c)
    (hc' : c ≤ Real.log 2 / 4) (ha : ∀ z ∈ ball (0:ℂ) s, Smooth Z z)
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
  obtain ⟨U,ω,C,_,hD⟩ := hp n hn M hm hw a hv F hf ρ hn' hh
  let x := (hD.run g (le_refl N) (fun t ht => ha t (ball_subset_ball hh ht))).build
    (zero_le_one.trans hB) 0
  have he := ((x.cut hc').bound hB hc (show z ∈ ball (0:ℂ) ρ by simpa using hρ)).1
  rw [recover_mean Z F B ρ a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < price B ρ a from Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left he (by unfold price; positivity)).trans_eq ?_
  rw [price,mul_left_comm,← Real.exp_add,mul_assoc B (exp _),← Real.exp_add]
  have hhρ : ρ*((a:ℝ)+1) = ‖z‖*((a:ℝ)+1)+s/2 := by
    unfold ρ
    rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  rw [mul_assoc B ρ,hhρ,Nat.cast_zero]
  congr 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
