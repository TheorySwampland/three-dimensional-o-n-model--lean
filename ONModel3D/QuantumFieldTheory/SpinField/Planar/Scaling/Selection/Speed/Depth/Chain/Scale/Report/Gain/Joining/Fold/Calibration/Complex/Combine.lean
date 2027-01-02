module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Order

/-! Superpose marked exterior measurements before estimating their terminal values. The interpolation coefficients are shared by every cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset Filter Metric
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt inserted)
open Translation.Reversal.Normalize (punctured)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)
open scoped Classical Topology

variable {m j N : ℕ} {r u δ H C K s : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M W : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading} {L : Finset SlotIndex}
    {J : Finset SlotIndex → ℂ → ℂ} {y : ℝ → Finset SlotIndex → ℂ}
    {x : ℝ → Reading} {a : ℂ → Reading}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {P : Type} [Fintype P]

theorem combine (w : P → ℂ) (R : P → Finset SlotIndex → ℂ)
    (V : P → Reading) (h : ∀ p, Exact m H U t N M₀ (V p) (R p))
    (hb : ∀ T ∈ packets H (outside H (U 1) M₀), b T = ∑ p, w p * V p T) :
    Exact m H U t N M₀ b (fun L => ∑ p, w p * R p L) := by
  constructor
  · intro T ht
    rw [hb T ht,mul_sum]
    exact sum_congr rfl fun p _ => by rw [(h p).initial T ht,mul_left_comm]
  intro j hj M L hr v hv ha T ht
  simp only [Complex.real_smul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by
    rw [(h p).step j hj M L hr v hv ha T ht,mul_sum]
    exact sum_congr rfl fun c _ => by rw [Complex.real_smul,mul_left_comm]

theorem start_support (hw : W ⊆ U 1)
    (ht : T ∈ packets H (outside H (U 1) M)) :
    W ∪ Acceleration.Register.support T ⊆ U 1 := by
  refine union_subset hw ?_
  intro x hx
  obtain ⟨X,hX,hx⟩ := Acceleration.Register.mem_support.mp hx
  have he := Translation.Packet.outside_subset _ _ _ ((mem_packets.mp ht).1 hX)
  exact mem_powerset.mp (mem_filter.mp he).1 hx

open Translation.Reversal.Normalize (Restores)
variable {G : ℂ → Finset Site → ℂ} {G' : P → ℂ → Finset Site → ℂ}

theorem combine_restored (w : P → ℂ) (ht : t ≠ 0)
    {f : Finset Site → ℂ} (hG : Restores (U 1) t G f)
    (u : P → Finset Site → ℂ) (hu : ∀ p, Restores (U 1) t (G' p) (u p))
    (he : ∀ X, G t X = ∑ p, w p * G' p t X)
    (hw : W ⊆ U 1)
    (R : P → Finset SlotIndex → ℂ)
    (h : ∀ p, Exact m H U t N M₀ (inserted (u p) W) (R p)) :
    Exact m H U t N M₀ (inserted f W) (fun L => ∑ p, w p * R p L) := by
  refine combine w R (fun p => inserted (u p) W) h ?_
  intro T hT
  have hx := start_support hw hT
  apply mul_left_cancel₀ (pow_ne_zero (W ∪ Acceleration.Register.support T).card ht)
  unfold inserted
  rw [← hG _ hx,he,mul_sum]
  exact sum_congr rfl fun p _ => by rw [hu p _ hx,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
