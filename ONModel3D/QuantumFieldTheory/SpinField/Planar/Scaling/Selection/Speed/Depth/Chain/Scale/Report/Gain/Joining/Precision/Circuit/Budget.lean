module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Payment.Layer

/-! Pass the finite coefficient profile to the exact marked mesh schedule at any starting level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site}
    {S : Finset Marked} {w : Marked → ℝ}
open Fast (On charge charge_nonneg absorb below)
variable {A E : Finset Site → Type} [∀ X, Fintype (A X)]
    [∀ X, NormedAddCommGroup (E X)]
    {r L Z δ P K : ℝ} {D : ℕ → Finset (Finset Site)}
    {z : ℕ → ℝ} {d : ℕ → ∀ X, A X → E X} {j N : ℕ}
open Translation.Packet (allowance)
open Real (exp log)
open Precision.Partition (payment)

theorem priced {i M : ℕ}
    (hs : ∀ X ∈ D (i+j), Count.Connected H X)
    (hq : 0 < q) (ha : Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hk : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hm : 0 < M)
    (hp : On q (D (i+j)) (d (i+j)) (K * (((width m:ℝ)^M)⁻¹)^(i+j))) :
    Draw.Priced m (D (i+j)) (payment (d (i+j)))
      (schedule (Translation.Packet.allowance m H*K) ((((width m:ℝ)^M)⁻¹)^i) j) := by
  have h₀ := zero_lt_two.trans_le hb
  have hc : Fast.Priced (fun n => K * (((width m:ℝ)^M)⁻¹)^n) (width m) M K :=
    fun _ => le_rfl
  have hA : 0 ≤ Translation.Packet.allowance m H := mul_nonneg (Nat.cast_nonneg _) (Count.fee_pos H 2).le
  have hw (X) (hX : X ∈ D (i+j)) :
      payment (d (i+j)) X * exp (log (q^2)*(X.card-1:ℕ)) ≤ K * (((width m:ℝ)^M)⁻¹)^(i+j) :=
    (Fast.exponential hq X _).trans_le (hp X hX)
  exact fun y => (Draw.payment_budget hs m (by positivity) ha hw y).trans
    (hc.tail hb hm hk hA i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
