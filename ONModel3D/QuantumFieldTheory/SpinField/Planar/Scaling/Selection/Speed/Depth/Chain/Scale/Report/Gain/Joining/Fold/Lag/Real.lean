module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.AnyOrder
public import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic.Positivity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Read

@[expose] public section
noncomputable section

/-! At the moving center the degree n diagonal uses only the polynomial
of degree m ≥ n. No symmetry of the given multilinear series is needed. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Selection.Path
open scoped Topology

open Finset FormalMultilinearSeries

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ}

private def shortSeries (p : FormalMultilinearSeries ℝ X Y) (m : ℕ) :
    FormalMultilinearSeries ℝ X Y := fun i => if i ≤ m then p i else 0

private theorem polynomial_series (p : FormalMultilinearSeries ℝ X Y) (m : ℕ) :
    HasFPowerSeriesAt (p.partialSum (m+1)) (shortSeries p m) 0 := by
  have he (i : ℕ) (hi : m < i) : shortSeries p m i = 0 :=
    ite_eq_right (not_le.mpr hi)
  refine ⟨⊤, ((shortSeries p m).radius_eq_top_of_eventually_eq_zero
    ((eventually_gt_atTop m).mono he)).ge, by simp, ?_⟩
  intro x _
  rw [zero_add]
  have hsum (i : ℕ) (hi : i ∉ range (m+1)) :
      shortSeries p m i (fun _ => x) = 0 := by
    rw [he i (not_lt.mp (mt mem_range.mpr hi)),_root_.zero_apply]
  have heq : (∑ i ∈ range (m+1), shortSeries p m i (fun _ => x)) =
      p.partialSum (m+1) x := by
    exact sum_congr rfl fun i hi => by
      rw [shortSeries,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [← heq]
  exact hasSum_sum_of_ne_finset_zero hsum

def jetValue (f : X → ℝ) (n : ℕ) (x : X) :=
  (n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => x)

theorem polynomial_at {f : Y → ℝ} {q : FormalMultilinearSeries ℝ Y ℝ}
    (p : FormalMultilinearSeries ℝ X Y) (hf : HasFPowerSeriesAt f q (origin p))
    (hn : n ≤ m) (x : X) :
    jetValue (f ∘ p.partialSum (m+1)) n x = q.comp (centered p) n (fun _ => x) := by
  rw [← Selection.Path.partialSum_zero p m] at hf
  obtain ⟨r,hr⟩ := hf.comp (polynomial_series p m)
  rw [jetValue,hr.iteratedFDeriv_eq_sum_of_completeSpace,sum_const,card_univ,
    Fintype.card_perm,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
  refine sum_congr rfl fun c _ => congrArg (q c.length) ?_
  funext i
  simp only [applyComposition,shortSeries,centered,
    ite_eq_left ((c.blocksFun_le i).trans hn),ite_eq_right (Nat.ne_of_gt (c.blocks_pos (c.blocksFun_mem_blocks i)))]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Read every arm from the same finite input table at order n.
The derivative here is of the actual frame evaluated on that table. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Wide)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {d : ℕ → ℕ}

def realArm (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ) (s n : ℕ) (x y : X) (b : ι) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (d s), ∑ c,
    jetValue (armAt B u j b c ∘ (p s).partialSum (n+1)) i x *
      U (j*F.long+F.long) s (n-i) (fun _ => x) y c

set_option maxHeartbeats 900000 in
theorem read_poly (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) :
    ∀ᶠ s in l, ∀ U d n x y b, lag_sum F.long (atTable a (F.slice o u.width) p)
      U d s n x y b = realArm B u p U d s n x y b := by
  filter_upwards [read_arms B u hp ha ho] with s hs U d n x y b
  obtain ⟨A,hA,hE⟩ := hs
  rw [hE]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => sum_congr rfl fun c _ => ?_
  rw [polynomial_at (p s) (hA j b c) (Nat.le_of_lt_succ (mem_range.mp hi))]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
