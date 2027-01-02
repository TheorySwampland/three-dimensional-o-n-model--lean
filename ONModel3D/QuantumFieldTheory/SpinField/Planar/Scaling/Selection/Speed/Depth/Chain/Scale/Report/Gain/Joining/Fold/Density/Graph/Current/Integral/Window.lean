module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Association
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Linear
import Mathlib.Tactic.Linarith

/-! Cover both actual clocks by the single physical truncation threshold. Every retained diagonal is then exactly the convolution with the measured column. -/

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

omit [MeasurableSpace ι] in
theorem lower (hs : Shift.Encoded c.ρ (A₀) S) (s n : ℕ) (x y : X) (a j : ℤ)
    (hj : ((a+j).natAbs:ℝ) ≤ Meet.Weight.threshold w J s) (i : ι) :
    branch (a+j) (S s n (fun _ => x)) y i =
      c.ρ^(a+j).natAbs * Phase.column R U (j+a) s n (fun _ => x) y i := by
  have he := hs s n (fun _ => x) (a+j)
  rw [Period.projected,ite_eq_left hj] at he
  have hd : outer_response (ContinuousLinearMap.id ℝ (ι → ℝ)) (Phase.column R U (a+j))
      s n (fun _ => x) = Phase.column R U (a+j) s n (fun _ => x) :=
    Period.exact_diagonal (identity_ok.after _) s n x
  rw [hd] at he
  rw [he,add_comm j a]
  rfl

theorem diagonal (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (ha : Term.Recorded l w (budget ι F D) c.ε A T)
    (hs : Shift.Encoded c.ρ (A₀) S) (B : ℝ) (b : ℕ) :
    ∀ᶠ s in l, ∀ n m : ℕ, n ≤ m → ∀ (x y : X) (a : ℤ) (p : Hulled), |(a:ℝ)| ≤ B*window w s →
      Time.extent F p ≤ B*window w s → D p →
      ∀ j ∈ Icc (-(depth w b s:ℤ)) (depth w b s:ℤ),
      branch a (piece c A S s n x j) y p = part F δ γ T R U s m n x y a p j := by
  let C := B+B+((b:ℝ)+1)
  obtain ⟨t,ht⟩ := exists_nat_ge C
  filter_upwards [hw.large,hw.upper_depth b,ha C,
    (Contact.room hw hJ.nonneg hJ.room).graphs t] with s hw₀ hb hA h₁ n m hnm x y a p h₀ hp hv j hj
  have hj' : |(j:ℝ)| ≤ ((b:ℝ)+1) * window w s := by
    have ht' : j.natAbs ≤ depth w b s := by rw [mem_Icc] at hj; omega
    simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le.mpr ht').trans hb
  have hC : |(a:ℝ)| + Time.extent F p + |(j:ℝ)| ≤ C * window w s := by
    unfold C
    linarith only [h₀,hp,hj']
  have hg : ((a+j).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_add]
    refine (abs_add_le _ _).trans (le_trans ?_
      ((mul_le_mul_of_nonneg_right ht (zero_le_one.trans hw₀)).trans h₁))
    exact (add_le_add (le_add_of_nonneg_right (Time.height_nonneg _ _)) le_rfl).trans hC
  rw [piece,map_sum,_root_.sum_apply,part]
  refine (map_sum (Table.eval p) _ _).trans (Finset.sum_congr rfl fun e he => ?_)
  have he' := (mem_range_succ_iff.mp he).trans hnm
  rw [wave_read]
  exact point c D a j p _ _ y (fun i => coeff e (T s m x (a,j,p,i))) _
    (fun i => hA m e he' x (a,j,p,i) hv hC) (lower c hs s (n-e) x y a j hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
