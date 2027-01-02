module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Clock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For the vacuum and point chains the outer radius controls the upper clock and an actual last leg or mark controls the lower clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

open Network.Flow (Fit Tuning)
open Shift (stamp)
open Real (logb)
variable {N : Tuning κ}

theorem vacant_span (hf : Fit F) (i : Fin F.ends.count) (j : ℕ) :
    Flow.breadth F.ratio.val (F.vacantChain i j).2 ≤ 8 * F.ratio.val^j := by
  have h := hf.span_vacantChain (ε := 0) zero_le_one
    (by rw [zero_mul]; exact F.ends.unit.property.le) i j
  have hv := one_le_pow₀ (n := j) F.ratio_ge
  have hu : 1 ≤ 4 * (1 * F.ratio.val^j) := by rw [one_mul]; linarith
  exact (h.breadth_le one_pos hu).trans_eq (by ring)

theorem vacant_lower (F : Frame κ) (i : Fin F.ends.count) (j : ℕ) :
    0 ≤ Flow.period F.ratio.val F.period (F.vacantChain i (j+1)) := by
  have h : 1 * F.ratio.val^j ≤
      Flow.breadth F.ratio.val (Flow.ring Frame.unit (j+1)).2 :=
    Flow.last_le_breadth _ (Flow.ring Frame.unit (j+1)).2 ⟨0,Nat.one_pos⟩
  rw [one_mul] at h
  rw [F.vacantChain_eq,Flow.period]
  exact Int.floor_nonneg.mpr (Real.logb_nonneg F.period_gt
    (((one_le_pow₀ F.ratio_ge).trans h).trans (Flow.Room.Below.left _ _ _).diameter))

theorem delay_vacant (hf : Fit F) (hp : 8 < F.period) :
    Delay (fun a (i : Fin F.ends.count) j => stamp F (a,F.vacantChain i j)) := by
  let d := fun (i : Fin F.ends.count) j =>
    Flow.period F.ratio.val F.period (F.vacantChain i j)
  obtain ⟨m,hm⟩ := (show ∀ᶠ m in atTop, ∀ i, (d i 0).natAbs ≤ m from
    eventually_all.mpr fun _ => eventually_ge_atTop _).exists
  refine ⟨m,F.long,fun a i j => ?_⟩
  change (d i j + a).natAbs ≤ _
  have ht : (d i j).natAbs ≤ m + F.long*j := by
    cases j with
    | zero => exact (hm i).trans (Nat.le_add_right ..)
    | succ j =>
      have h : 0 ≤ d i (j+1) := vacant_lower F i j
      have hu : d i (j+1) ≤ ((F.long*(j+1):ℕ):ℤ) := period_upper hp _ _ (vacant_span hf i _)
      omega
  exact (Int.natAbs_add_le _ _).trans (by omega)

theorem point_span (hf : Fit F) (hs : F.Soft N) (i : Fin F.ends.count) (c : Fin 2) (j : ℕ) :
    Flow.breadth F.ratio.val (F.pointChain N i c j).2 ≤ 8 * F.ratio.val^0 := by
  have h := hf.span_pointChain hs (ε := 0) zero_le_one
    (by rw [zero_mul]; exact F.ends.unit.property.le)
    (by rw [zero_mul]; exact (F.finer N.soft).property.le) i c j
  have hr := F.summit_ge (F.innerUnit N j) j
  have hu := hr.trans (le_mul_of_one_le_left (F.summit _ _).property.le
    (by norm_num : (1:ℝ) ≤ 4))
  refine (h.breadth_le (F.innerUnit N j).property hu).trans ?_
  rw [F.innerUnit_val,mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ F.ratio.property.ne'),
    one_mul,pow_zero,mul_one]
  have hv : (F.finer N.core).val ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le)
  linarith only [hv]

theorem point_lower (F : Frame κ) (N : Tuning κ) (i : Fin F.ends.count) (c : Fin 2) (j : ℕ) :
    -((F.long*j + N.soft : ℕ):ℤ) ≤ Flow.period F.ratio.val F.period (F.pointChain N i c j) := by
  have h : (F.leafUnit N j).val ≤
      Flow.breadth F.ratio.val (Flow.leaf ((0,F.leafUnit N j),c)).2 :=
    Flow.last_le_breadth _ (Flow.leaf ((0,F.leafUnit N j),c)).2 ⟨0,Nat.one_pos⟩
  rw [Flow.period,Int.le_floor,F.pointChain_eq]
  refine le_trans ?_ (Real.logb_le_logb_of_le F.period_gt (F.leafUnit N j).property
    (h.trans ((Flow.Room.Below.right _ _ _).trans (Flow.Room.Below.right _ _ _)).diameter))
  rw [F.leafUnit_val,Real.logb_mul (inv_ne_zero (pow_ne_zero _ F.ratio.property.ne'))
    (F.finer N.soft).property.ne',Real.logb_inv]
  change _ ≤ -logb F.period ((F.period ^ F.long)^j) + logb F.period ((F.period ^ N.soft)⁻¹)
  rw [Real.logb_inv,Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one F.period_gt]
  push_cast
  exact le_of_eq (by ring)

omit [MeasurableSpace P] in
theorem delay_point (hf : Fit F) (hs : F.Soft N) (hp : 8 < F.period)
    (i : Fin F.ends.count) (c : P → Fin 2) :
    Delay (fun a p j => stamp F (a,F.pointChain N i (c p) j)) := by
  refine ⟨N.soft,F.long,fun a p j => ?_⟩
  let b := Flow.period F.ratio.val F.period (F.pointChain N i (c p) j)
  have ht : -((F.long*j + N.soft : ℕ):ℤ) ≤ b := point_lower F N i _ j
  have hu : b ≤ ((F.long*0:ℕ):ℤ) := period_upper hp _ _ (point_span hf hs i _ j)
  change (b+a).natAbs ≤ _
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
