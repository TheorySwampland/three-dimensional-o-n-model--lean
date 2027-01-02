module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Select the last whole relay segment above the polynomial cutoff. A lone starting row is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}

structure Cut (F : Flow.Frame κ) (K j i n : ℕ) : Prop where
  start : Live F K j (i+n*F.long)
  stop : (Axis.scale F (i+n*F.long) j).val < F.ratio.val*(j:ℝ)^K

theorem covered (hj : 1 ≤ j) (h : Live F K j i) : ∃ n, Cut F K j i n := by
  let U := (range (j+1)).filter fun n => Live F K j (i+n*F.long)
  have hp : U.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using h⟩⟩
  let n := U.max' hp
  have hh := (mem_filter.mp (max'_mem U hp)).2
  refine ⟨n,hh,lt_of_not_ge fun hu => ?_⟩
  have he : (Axis.scale F (i+n*F.long) j).val =
      F.ratio.val * (Axis.scale F (i+(n+1)*F.long) j).val := by
    have hs := congrArg Subtype.val (Axis.spread F (i+n*F.long) j 1)
    change F.ratio.val^1 * (Axis.scale F (i+n*F.long+1*F.long) j).val = _ at hs
    rw [pow_one,add_assoc,← add_mul] at hs
    exact hs.symm
  rw [he] at hu
  have h₀ := live_of_scale hj (le_of_mul_le_mul_left hu F.ratio.property)
  have h₁ : n+1 ∈ U := by
    have h₂ := (Nat.le_mul_of_pos_right (n+1) (Nat.pos_of_ne_zero F.long_pos)).trans
      ((Nat.le_add_left ..).trans h₀.1)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h₂),h₀⟩
  exact (Nat.lt_succ_self n).not_ge (le_max' U _ h₁)

theorem Cut.active (h : Cut F K j i n) (q : Fin (n+1)) :
    Live F K j (rung F i n q) := live_level h.start q

theorem Cut.volume (h : Cut F K j i n) (q : Fin (n+1)) :
    (j:ℝ)^K ≤ F.ratio.val^q.val * (Axis.scale F (i+n*F.long) j).val ∧
      F.ratio.val^q.val * (Axis.scale F (i+n*F.long) j).val ≤ F.period^j := by
  rw [show F.ratio.val^q.val * (Axis.scale F (i+n*F.long) j).val =
    (Axis.scale F (rung F i n q) j).val from congrArg Subtype.val (level_eq F i j n q)]
  exact ⟨(h.active q).2,below_top ..⟩

theorem Cut.length (h : Cut F K j i n) : n ≤ j :=
  (Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero F.long_pos)).trans ((Nat.le_add_left ..).trans h.start.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
