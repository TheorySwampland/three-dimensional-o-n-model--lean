module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Moving.Residual

/-! The projection at the moving sheet intertwines with the unweighted
one, both in its scalar and in its entire complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Eliminate (low)
open Letter.Period.Magnetic
open Initial.Window (shrink)
open Mark.Orbit (project idempotent)
open scoped Topology

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (hd : 3 ≤ d) (w₀ : Table.Map X.F.Tone)
    (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3) (k : ℕ)

local notation "E" => Mass X.F u
local notation "B" => X.F.ratio.val
local notation "L" => X.lower ht
local notation "o" => X.ordinaryTable hd w₀
local notation "z" => X.origin hd w₀

def compressed (c : Fin 2) (n : ℕ) (I : Fin 2 → E) :=
  (factor X.o η w₀)⁻¹ ^ n • (X.first h k w₀ I • X.h.phi X.c X.o c w₀) +
    X.remainder h n w₀ (I c)

variable (hw : denominator X.F (X.discount σ) (table X.m.a X.o η w₀) =
      denominator X.F (X.F.ratio.val^(Δ+2*σ)) (ladders (X.ordinaryTable hd w₀) η (X.origin hd w₀)))
    (hf : factor (X.ordinaryTable hd w₀) η (X.origin hd w₀) = factor X.o η w₀)
include hw hf

theorem first_at (I : Fin 2 → E) :
    X.first h k w₀ (fun i => X.T hd (I i)) = (L).first X.c o k z I := by
  rw [Room.first_apply,first,_root_.smul_apply,_root_.sum_apply,smul_eq_mul,hf]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  change X.viewNew w₀ (Room.far X.F k i)
      (X.T hd (I i) - X.remainder h 0 w₀ (X.T hd (I i))) = _
  have he : count (Room.far X.F k i).2 = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [X.remainder_at hd w₀ h ht hw,← map_sub,X.paired_at,he,pow_zero,one_mul]
  rfl

theorem compressed_at (I : Fin 2 → E) (c : Fin 2) (n : ℕ) :
    X.compressed w₀ h k c n (fun i => X.T hd (I i)) =
      X.T hd ((L).replacement X.c o k n c z I) := by
  have he : X.h.phi X.c X.o c w₀ = X.T hd ((L).phi X.c o c z) := by
    rw [Room.phi,Room.phi,dimension,dimension,hf,map_smul,T,tilt_point,atom_unmarked]
    · rfl
    exact Finset.sum_eq_zero fun _ _ => rfl
  rw [compressed,Room.replacement_apply,map_add,map_smul,map_smul,hf,he,
    X.first_at hd w₀ h ht k hw hf,X.remainder_at hd w₀ h ht hw]

theorem transfer_at (hr : Initial.Normal.Replaces (L) X.c o k)
    (O : Family) (hO : Mark.Book.Remote X.F O) (I : Fin 2 → E) (hI : project I = I)
    (c : Fin 2) (n : ℕ) :
    X.viewNew w₀ O (shrink X.h n (I c)) = X.viewNew w₀ O (X.compressed w₀ h k c n I) := by
  let Y := fun m i => cutoff (X.one_le hd) m (I i)
  let Z := fun m i => X.T hd (project (Y m) i)
  have hz : Tendsto Z atTop (𝓝 I) := by
    have hy : Tendsto (fun m i => X.T hd (Y m i)) atTop (𝓝 I) :=
      tendsto_pi_nhds.mpr fun i => tilt_limit (X.one_le hd) (I i)
    have hp := (project.continuous.tendsto I).comp hy
    rw [hI] at hp
    exact hp.congr (fun m => project_tilt (X.one_le hd) η (Y m))
  have he (m : ℕ) : X.viewNew w₀ O (shrink X.h n (Z m c)) =
      X.viewNew w₀ O (X.compressed w₀ h k c n (Z m)) := by
    have ha : shrink X.h n (Z m c) = X.T hd (shrink (L) n (project (Y m) c)) :=
      shrink_tilt (X.one_le hd) X.h (L) n _
    have hb : X.compressed w₀ h k c n (Z m) =
        X.T hd ((L).replacement X.c o k n c z (project (Y m))) :=
      X.compressed_at hd w₀ h ht k hw hf _ c n
    rw [ha,hb,X.paired_at,X.paired_at]
    exact congrArg (_ * ·) (hr O hO _ (idempotent _) c n)
  have hi := tendsto_pi_nhds.mp hz c
  have hp : Tendsto (fun m => X.compressed w₀ h k c n (Z m)) atTop
      (𝓝 (X.compressed w₀ h k c n I)) := by
    unfold compressed
    exact (tendsto_const_nhds.smul ((((X.first h k w₀).continuous.tendsto I).comp hz).smul
      tendsto_const_nhds)).add (((X.remainder h n w₀).continuous.tendsto _).comp hi)
  have hu := ((shrink X.h n).continuous.tendsto _).comp hi
  exact tendsto_nhds_unique ((((X.viewNew w₀ O).continuous.tendsto _).comp hu).congr he)
    (((X.viewNew w₀ O).continuous.tendsto _).comp hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
