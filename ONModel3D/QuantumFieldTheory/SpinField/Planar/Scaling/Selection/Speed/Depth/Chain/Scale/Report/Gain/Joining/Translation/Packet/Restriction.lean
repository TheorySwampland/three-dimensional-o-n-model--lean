module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Comparison
import Mathlib.Tactic.Positivity

/-! Keep all sparse prices on a smaller circle and use individual disk bounds for the finite exceptional trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T₀ : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}


variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z : Tilt A} {t : ℂ} {B c v : ℝ} {R : Register Site} {x : Tower Z t H m n ℓ c}

variable {w : Payments} {F : Record}

open Metric
open Reflect.Readout (Reads)
open Attach (Launch starts)
variable {f : Test A} {W : Finset Site} {s : ℝ}

open Filter
variable {N N' e h : ℕ} {Z' : Tilt A} {T : ℕ → Tilt A}
    {d : Run m H N ℓ Z M f s B c} {d' : Run m H N' ℓ Z' M f s B c}

variable {s' K η : ℝ}

omit [Fintype A] [Nonempty A] in
theorem restrict_ledger (h : Ledger T s) (he : s' ≤ s) : Ledger T s' := by
  intro p k
  obtain ⟨b,d,e,h,hb,hd,hv⟩ := h p k
  refine ⟨b,d,e,h,hb,hd,?_⟩
  filter_upwards [hv] with j hj n hn l hl V hV hp a ha f hf
  obtain ⟨y,z,hy,hz,ht⟩ := hj n hn l hl hV hp a ha hf
  have hi : ball (0:ℂ) s' ⊆ ball 0 s := ball_subset_ball he
  exact ⟨y,z,⟨hy.regular.mono hi,fun t h => hy.paid t (hi h)⟩,
    ⟨hz.regular.mono hi,fun t h => hz.paid t (hi h)⟩,ht⟩

theorem finite_disk [MeasurableSingletonClass A] (hd : ∀ i, (T i).Disk η K) (N : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ η ∧ ∀ i < N, ∀ z ∈ ball (0:ℂ) a, (T i).partition z ≠ 0 := by
  induction N with
  | zero => exact ⟨η,(hd 0).pos,le_rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ N ih =>
    obtain ⟨a,ha,hb,h⟩ := ih
    have ht : 0 < (T N).disk η := div_pos (hd N).pos (by positivity)
    refine ⟨min a ((T N).disk η),lt_min ha ht,(min_le_left ..).trans hb,?_⟩
    intro i hi z hz
    by_cases he : i = N
    · subst i
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2)
        ((hd N).lower (ball_subset_ball (min_le_right ..) hz)))
    exact h i (by omega) z (ball_subset_ball (min_le_left ..) hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
