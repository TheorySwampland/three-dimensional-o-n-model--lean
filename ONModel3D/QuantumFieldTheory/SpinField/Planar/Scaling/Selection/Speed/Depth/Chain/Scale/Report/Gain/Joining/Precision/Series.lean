module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Tables
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Scale

/-! Reuse the very same corrected channel series for every comparison
radius. The rate need only be decreased when the finite-volume
estimate spends one order on the number of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Reference Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds)
open Joining.Passage (Process Tables)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m M : ℕ} {a : Bounds} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {hq : Trace.Strict q} {β : Group3 →* Equiv.Perm A}
    {x : Process β a t s} {B : ℝ}


variable {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {D : ℝ}

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem same_rule {K L : Channel (width m) A} (hK : Meet.Mixing.Interior K)
    (hL : Meet.Mixing.Interior L) (e : K = L) : rule hK 0 = rule hL 0 := by
  subst L
  rfl

theorem rows_of_series {N : ℕ} (z : Calibration.Series β hc N D) (hD : 0 ≤ D)
    (hr : r.kernel = rule hc 0)
    (he : ∀ i, x.channel i = z.channel i) (hM : M ≤ N) :
    RowsAt x (width m) M D := by
  intro i w
  rw [hr,same_rule (x.interior i) (z.interior i) (he i)]
  exact (z.rows i w).trans (mul_le_mul_of_nonneg_left
    (Transport.rate_le (by exact_mod_cast (show 1 ≤ width m by unfold width; omega)) hM i) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
