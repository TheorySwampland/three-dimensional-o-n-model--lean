module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Index

/-! Each optional correction pays for exactly one omitted singleton of the packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet output size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)
open Lift (Vacant)
variable {M : Finset Site} {t C L : ℝ}

theorem charge (hD : Packet H D) (hv : Vacant m M V D)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    (L*t)^(missing m D V).card * (Cluster.price q C (size D) D.card * t^V.card) ≤
      Cluster.price q (max 1 L * C) (size D) D.card * t^D.card := by
  have hd := Cluster.size_lower hD
  have hk := card_sdiff_add_card_eq_card hv.1
  have hl : L^(D \ V).card ≤ (max 1 L)^size D :=
    (pow_le_pow_left₀ hL (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (by omega))
  rw [missing_card hv,Cluster.price,Cluster.price,mul_pow,mul_pow]
  calc
    _ = L^(D \ V).card *
        (C^size D * ((q^2)^(size D-D.card))⁻¹ * (t^(D \ V).card * t^V.card)) := by ring
    _ ≤ _ := by
      rw [← pow_add,hk]
      exact (mul_le_mul_of_nonneg_right hl (by positivity :
        0 ≤ C^size D * ((q^2)^(size D-D.card))⁻¹ * t^D.card)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise
end
