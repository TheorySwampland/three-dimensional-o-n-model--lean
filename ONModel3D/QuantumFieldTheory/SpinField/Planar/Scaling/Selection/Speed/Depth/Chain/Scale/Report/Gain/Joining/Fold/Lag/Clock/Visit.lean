module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Cocycle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Block

/-! Realize all finite offsets at zero lag or at the lower endpoint by the same recentered finite block and the same Taylor order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Meet Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Meet.Weight (actual threshold)
open Align (Through)
open scoped Topology Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {l : Filter ℕ} {w J : ℕ → ℝ} {v : Family ℕ X X}
    [FiniteDimensional ℝ X]

open Finset Ordinary Network

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : Family ℕ X Y} {k : ℕ} {P : Family ℕ X (Flow.Seq Y)}

set_option maxHeartbeats 1350000

theorem visit (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (h₀ : ∀ s, R s 0 = 0) (hf : Recenter.Follows l w J R v)
    (ht : Tendsto (fun s => origin (v s).derivSeries) l (𝓝 0))
    (hp : Encodes k (lagCut w J (action R p)) P) (C n : ℕ) :
    ∀ᶠ s in l, ∀ i : ℕ, i+C ≤ actual w J s → ∀ x d,
      (action R (Move.read (block k C) P) i s).partialSum (n+1) x d =
        sample R p s n x (-((i+d.val:ℕ):ℤ)) := by
  have hN := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).1
  filter_upwards [cocycle hw hJ h₀ hf ht C n,hJ.contains hw (hN.eventually_ge_atTop C) 1]
    with s hc hs i hi x d
  rw [one_mul] at hs
  have hh : (C:ℝ) ≤ Meet.Weight.threshold w J (s-i) :=
    Depth.inside ((show Nat.dist s (s-i) ≤ actual w J s by
      unfold Nat.dist; omega).trans_lt (Nat.cast_lt.mp hs))
  have hd : (d.val:ℝ) ≤ Meet.Weight.threshold w J (s-i) :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ d.isLt)).trans hh
  let L : (Fin (C+1) → Y) →L[ℝ] Y := ContinuousLinearMap.proj d
  let H := Move.read (block k C) P
  have hH : L.compFormalMultilinearSeries (H (s-i)) = action R p d.val (s-i) := by
    funext j
    ext1 z
    have he := block_coord hp C d (s-i) j z
    rw [lagCut,ite_eq_left hd] at he
    exact he
  have he : Through n (L.compFormalMultilinearSeries (action R H i s))
      (action R p (i+d.val) s) := by
    rw [action,show move (-(i:ℤ)) s = s-i by unfold move; omega,
      ← Series.linear_comp,hH,action,action,FormalMultilinearSeries.comp_assoc,
      show move (-(d.val:ℤ)) (s-i) = move (-((i+d.val:ℕ):ℤ)) s by unfold move; omega]
    exact (Through.refl n _).comp (hc i hi d.val (Nat.le_of_lt_succ d.isLt))
  change L ((action R H i s).partialSum (n+1) x) = _
  rw [sample_neg,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.partialSum,map_sum]
  exact sum_congr rfl fun j hj =>
    congrArg (fun f => f (fun _ => x)) (he j (Nat.le_of_lt_succ (mem_range.mp hj)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
