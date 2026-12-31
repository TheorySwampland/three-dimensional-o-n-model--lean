module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Initial
import Mathlib.Tactic.Positivity

/-! Initial prediction on the alphabet of entire microscopic cells.
The first transition is of width one and contributes no volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

open Recovery.Layer.Band.Tree (combine group grid index_iff)
open History (Stage)
open scoped RealInnerProductSpace

variable {U : Type} [Fintype U] {K : Word A m → Law U} {b : U → B}
    {H : Word A m → Law B} {l : List (Stage (Word A m × U))} {a : Bounds}

theorem Certified.prediction_slim (h : Certified a hp hq H K b l) (hy : Adjoint H V Y)
    (hd : 0 < d) (hk : 2 ≤ k) (hv : Slim hp (2*k) d D V) :
    Slim hq k (endRate k a.c d) (endCost k a.c a.C d D) Y := by
  have ht := hy.endpoints h.reports h.output h.terminal (History.origin m).property
  have he : Endpoints hp hq (Meet.Restart.Layer.translate h.fine 0 V) Y a.c a.C 0 := by
    rw [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply]
    exact ht
  exact he.slim_shift a.terminal a.shield hd hk hv

def firstRate (a : Bounds) (k : ℕ) (d : ℝ) :=
  min (endRate k a.c d) (a.decay k)

def firstPrice (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (s k : ℕ) (d D : ℝ) :=
  endCost k a.c a.C d (2*(D+D)) + 2*a.amount A U 0 s k

theorem firstRate_pos (a : Bounds) (hk : 2 ≤ k) (hd : 0 < d) : 0 < firstRate a k d :=
  lt_min (endRate_pos k a.terminal hd hk) (a.decay_pos (by omega))

variable [Nonempty A] [Nonempty U] {F : ∀ r, Word A r → ℝ}
    {K₀ : Word A 0 → Law U} {H₀ : Word A 0 → Law B} {s : List (Stage (Word A 0 × U))}

theorem firstPrice_pos (a : Bounds) (A U : Type) [Fintype A] [Nonempty A] [Fintype U] [Nonempty U]
    (s k : ℕ) (hd : 0 < d) (hD : 0 < D) : 0 < firstPrice a A U s k d D :=
  add_pos (endCost_pos k _ a.shield hd (by positivity)) (mul_pos zero_lt_two (a.amount_pos _ _ _ _ _))

theorem Certified.first_slim (h : Certified a hp hq H₀ K₀ b s)
    (hd : 0 < d) (hk : 2 ≤ k) (hf : Decays p (2*k) d D F) :
    Slim hq k (firstRate a k d) (firstPrice a A U s.length k d D) (h.initial F) := by
  have he := h.first_pair F
  rw [block_single] at he
  have hv := h.prediction_slim he hd hk (slim_layers hp (by omega) hd
    (Tier.zeroMean_decays (by omega) hf))
  exact (hv.mono (min_le_left _ _) le_rfl).add (by omega)
    ((h.centered hk).2.1.mono (min_le_right _ _) le_rfl)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
