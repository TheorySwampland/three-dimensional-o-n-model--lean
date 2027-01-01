module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Linear

/-! Bound the change in every row of the actual finite experiment from the registered child activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

def Controlled : Prop :=
  ∀ z ∈ M, ∀ w a, (P z w).mass a =
    (rule hc 0 w).mass a + y.edit.change p (Parent.inputs l h m d z) w a

def allowance (l : Length F u r δ) (η : Wide) (A : Type) [Fintype A] (J : ℝ) :=
  Fintype.card A * (J * l.up.cost η)

include y in
theorem allowance_nonneg : 0 ≤ allowance l η A J :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (y.edit.fee_nonneg.trans y.fee)
    (zero_le_one.trans (l.up.cost_one η)))

variable {l y p d M P}

theorem Controlled.bound (e : Controlled l y p d M P) {s : ℝ}
    (ha : Fast.On q S d s) (hs : 0 ≤ s)
    (hz : ∀ z, {z} ∉ S → d {z} = 0) (z : Site) (hm : z ∈ M) (w : Word A m) :
    ∑ a, |(P z w).mass a - (rule hc 0 w).mass a| ≤ allowance l η A J * s := by
  have ho := mul_nonneg (zero_le_one.trans (l.up.cost_one η)) hs
  have hx := y.edit.bound p _ ho (Parent.input_bound l h d z ha hs hz) w
  refine le_trans (sum_le_sum (s := univ) (fun a _ => ?_))
    (le_of_eq (show ∑ _ : A, J * (l.up.cost η * s) = _ by
      rw [sum_const,card_univ,nsmul_eq_mul,allowance,mul_assoc,mul_assoc]))
  rw [e z hm w a,add_sub_cancel_left]
  exact (hx a).trans (mul_le_mul_of_nonneg_right y.fee ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
