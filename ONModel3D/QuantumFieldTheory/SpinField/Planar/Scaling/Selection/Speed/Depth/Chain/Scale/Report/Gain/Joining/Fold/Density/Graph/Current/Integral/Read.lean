module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Window

/-! The signed history is read on the complete center window. Its geometric tail is removed in norm before any exterior reference, direction, or physical point is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100

open Meet.Resolvent (Sequence)
open PowerSeries (coeff)
variable {κ ι X : Type} [Fintype ι] [MeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {δ γ : ℝ}
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {T : Term.Sample X (Address ι)} {D : Hulled → Prop}
    {A : Family ℕ X (Table.Map (Address ι))}
    {S : Family ℕ X (Both (X →L[ℝ] (ι → ℝ)))}
    (c : Rate F δ γ)

local notation "A₀" => Period.projected w J R (ContinuousLinearMap.id ℝ (ι → ℝ)) U

theorem observation (a : ℤ) (y : X) (p : Hulled)
    (T : Both (X →L[ℝ] Table.Map Hulled)) (hy : ‖y‖ ≤ 1) :
    |branch a T y p| ≤ ‖T‖ := by
  rw [← Real.norm_eq_abs]
  exact (Table.norm_eval_le _ _).trans (((branch a T).le_opNorm y).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (Resolve.branch_bound T a)))

theorem reads (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hA : BoundedCoeff l A) (hS : BoundedCoeff l S)
    (ha : Term.Recorded l w (budget ι F D) c.ε A T)
    (hs : Shift.Encoded c.ρ (A₀) S) : Reads l w F δ γ D T R U (result c A S) := by
  intro n M C
  filter_upwards [tail c hw hA hS n M] with b hb
  filter_upwards [hb,diagonal c hw hJ ha hs C b] with s ht he m hm x y hx hy a p ha' hp hv
  let L := (Table.eval p).comp ((ContinuousLinearMap.apply ℝ (Table.Map Hulled) y).comp
    (branch (E := X →L[ℝ] Table.Map Hulled) a))
  let J₀ := Icc (-(depth w b s:ℤ)) (depth w b s:ℤ)
  have hL : |L (result c A S s n (fun _ => x) - ∑ j ∈ J₀, piece c A S s n x j)| ≤ w s^M :=
    (observation a y p _ hy).trans (ht x hx)
  have hsum : (∑ j ∈ J₀, L (piece c A S s n x j)) = ∑ j ∈ J₀, part F δ γ T R U s m n x y a p j :=
    Finset.sum_congr rfl (he n m hm x y a p ha' hp hv)
  rw [map_sub,map_sum,hsum] at hL
  exact hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
