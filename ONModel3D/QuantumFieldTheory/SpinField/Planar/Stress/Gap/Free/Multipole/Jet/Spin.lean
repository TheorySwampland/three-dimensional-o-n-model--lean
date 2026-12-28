module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Primary
import Mathlib.Tactic.FinCases

/-! # Spin of a direction-independent radial coefficient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]


variable {F : Section W H} {A : Action W} {δ d : ℝ} {x : W} {z : Point 2}
    {m j : ℕ} {D : W → Prop}

open QFTInfra.CFT (axis)

theorem unit_axis (i : Fin 3) : radius (axis (d := 2) i) = 1 := by
  simp [radius,axis,Pi.single_apply]

private theorem fix_axis (i : Fin 3) (t : ℝ) :
    (Velocity.M (i+1) (i+2)).field (t • axis i) = 0 := by
  fin_cases i <;> simp [Velocity.rotation,axis]

private theorem cycle {E : Type} [AddCommGroup E] [Module ℝ E]
    (R : Action E) (i : Fin 3) : R.M (i+1) (i+2) = R.T i := by
  fin_cases i <;> rfl

theorem Balanced.stream_axis (hb : Balanced A δ F) (ha : A.Law)
    (j : ℕ) (i : Fin 3) (x : W) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (onRange F A δ).T i (stream F j x (axis i) t) =
      stream F j (A.T i x) (axis i) t := by
  have h := hb.atom_M ha x (i+1) (i+2) (good_smul (unit_axis i) ht)
  rw [cycle,cycle,fix_axis,map_zero,add_zero] at h
  simp only [stream,map_smul]
  exact congrArg ((t^j) • ·) (Subtype.ext h)

theorem Ready.axis (q : Ready F A δ D j) (h : Family A δ d m F D)
    (hx : D x) (i : Fin 3) :
    (charges F A δ).T i (q.value hx (unit_axis i)) =
      q.value (h.axis hx i) (unit_axis i) := by
  rw [charges,Ready.value,Ray.last_T (h.balance.law h.law) h.balance.radial]
  apply Subtype.ext
  apply tendsto_nhds_unique (Ray.tendsto_last
    ((Ray.channel (onRange F A δ) (inc F)).T i (q.path hx (unit_axis i))))
  apply (q.tendsto (h.axis hx i) (unit_axis i)).congr'
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with t ht
  exact congrArg (inc F) (h.balance.stream_axis h.law j i x ht).symm

def Ready.Common (q : Ready F A δ D j) : Prop :=
  ∀ ⦃x z w⦄ (hx : D x) (hz : radius z = 1) (hw : radius w = 1), q.value hx hz = q.value hx hw

theorem Ready.rotate (q : Ready F A δ D j) (h : Family A δ d m F D)
    (hc : q.Common) (hx : D x) (hz : radius z = 1) (i : Fin 3) :
    (charges F A δ).T i (q.value hx hz) = q.value (h.axis hx i) hz := by
  rw [hc hx hz (unit_axis i),q.axis h,hc (h.axis hx i) (unit_axis i) hz]

theorem Ready.spin (q : Ready F A δ D j) (h : Family A δ d m F D)
    (hc : q.Common) (hx : D x) (hz : radius z = 1) :
    (charges F A δ).Spin m (q.value hx hz) := by
  simp only [Action.Spin,Action.casimir,q.rotate h hc]
  simp only [Ready.value,← map_sum,← map_neg,← map_smul]
  apply congrArg (Ray.last _ _)
  apply Subtype.ext
  funext t
  have hs := h.spin hx
  unfold Action.Spin Action.casimir at hs
  simp only [Submodule.coe_neg,Submodule.coe_sum,Submodule.coe_smul_of_tower,Pi.neg_apply,
    Finset.sum_apply,Pi.smul_apply,path,stream,← Finset.smul_sum,← map_sum,← smul_neg,
    ← map_neg,hs,map_smul]
  rw [smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
