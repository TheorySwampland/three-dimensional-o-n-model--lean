module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Kernel

/-! Keep the exact chosen physical atoms. The scalar coefficients used to represent a deleted region are absent from each individual branch. -/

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

theorem branch_packet {v : Marked} (h : v ∈ branches m H S M) : v.1 ∈ packets H S :=
  (mem_filter.mp h).2

inductive Reached (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (t : ℂ)
    (z : Reading) (C K : ℝ) (M₀ : Finset Site) (b₀ : Reading) (y₀ : ℝ) :
    ℕ → Finset Site → Reading → ℝ → Prop
  | start : Reached m H U t z C K M₀ b₀ y₀ 0 M₀ b₀ y₀
  | step {j : ℕ} {M : Finset Site} {b : Reading} {y : ℝ} {V : Marked} {A : Finset Site} (h : Reached m H U t z C K M₀ b₀ y₀ j M b y)
      (hv : V ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
      (ha : A ∈ selection H V.1 (outside H (U (j+1)) M)) :
      Reached m H U t z C K M₀ b₀ y₀ (j+1) (M.image (index 0 m) ∪ output m V.2)
        (ordinary m H (U (j+1)) t (rise m H U z t j) b A)
        (y * raw H C K (j+1) A)

theorem Reached.nonneg (h : Reached m H U t z C K M₀ b₀ y₀ j M b y)
    (hy : 0 ≤ y₀) : 0 ≤ y := by
  induction h with
  | start => exact hy
  | step _ _ _ ih => exact mul_nonneg ih raw_nonneg

def Priced (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (t : ℂ) (z : Reading)
    (C K L D₀ : ℝ) :=
  ∀ j < N, ∀ V ∈ packets H (labels H U (j+1)),
    row t (gas H (rise m H U z t j)) (raw H C K (j+1)) (support V) ≤
      ∏ X ∈ V, ‖feeAt L D₀ (j+1) X‖

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
