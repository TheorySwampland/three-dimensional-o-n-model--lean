module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Operator
import Mathlib.Tactic.Ring
/-! The total cost of the frozen choices controls every marked branch, including the empty terminal packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Turn.Draw (Marked output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal.Average (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)


open Translation.Reversal.Average (rise descend Legal)
open Translation.Reversal.Average (branches remainder nextMark)
open Translation.Packet (scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

open Translation.Reversal (raw raw_nonneg row column feeAt lastCost)
open Translation.Packet (weight)

variable {C K L D₀ B y : ℝ} {M₀ : Finset Site} {b₀ : Reading} {y₀ : ℝ}


theorem complete (g : Geometry m H r u δ) (hr : Legal m H U N z t)
    (hd : Priced m H U N t z C K L D₀) (hy₀ : 0 ≤ y₀)
    (hobs : ∀ M b y, Reached m H U t z C K M₀ b₀ y₀ N M b y →
      ∀ T ∈ packets H (outside H (U (N+1)) M),
        ‖b T‖ ≤ y * ∏ X ∈ T, ‖feeAt L D₀ (N+1) X‖)
    {n : ℕ} (hj : j+n = N) (h : Reached m H U t z C K M₀ b₀ y₀ j M b y)
    (hα : ‖α‖*y ≤ B/4) :
    Translation.Reversal.Average.Final m H U t z (feeAt L D₀) (lastCost L D₀ N t) B j
      (M.image (index 0 m)) (outside H (U (j+1)) M) b α n := by
  induction n generalizing j M b y B α with
  | zero =>
    rw [Nat.add_zero] at hj
    subst j
    rw [Translation.Reversal.Average.Final]
    intro T hT
    exact finish (hobs M b y h T hT) hα
  | succ n ih =>
    rw [Translation.Reversal.Average.Final]
    intro V hV
    have hp := branch_packet hV
    have hj' : j < N := by omega
    refine combine (β := 1)
      (f := fun A => ordinary m H (U (j+1)) t (rise m H U z t j) b A)
      (y := fun A => 4*(y * raw H C K (j+1) A))
      g.positive.le (fun _ => norm_nonneg _) ?_
      (charge (D := outside H (U (j+1)) M) hd hj' hp (h.nonneg hy₀) hα) ?_
    · intro T ht
      have he := selection_eq (Z := U (j+1)) (M := M)
        (P := labels H U (j+2)) g hp ht (hr j hj') b
      unfold descend labels
      rw [he,mul_sum]
      exact sum_congr rfl fun _ _ => by simp only [one_mul,mul_assoc]
    · intro A hA
      exact ih (j := j+1) (by omega) (h.step hV hA) (by rw [norm_one,one_mul]; exact le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
