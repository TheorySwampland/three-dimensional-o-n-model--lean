module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Arms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Rung
import Mathlib.Tactic.Ring

/-! Read the lower inner template at each cut with the ordinary table and inserted column in the same centered coordinates. The integer truncation retains an even number of arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move
open Meet.Resolvent (Sequence)
open scoped Topology Ring

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))}

def actualArms (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (X →L[ℝ] (ι → ℝ))) (d : ℕ → ℕ)
    (s n : ℕ) (x y : X) (b : ι) :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (2*d s), ∑ c,
    jetValue (armAt B u j b c ∘ (action R p (j*F.long+F.long) s).partialSum (n+1)) i x *
      U (j*F.long+F.long) s (n-i) (fun _ => x) y c

theorem both (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width))) (b : ℕ) :
    ∀ᶠ s in l, ∀ n x y i, actualArms B u R p U (depth w b) s n x y i =
      shiftedSum F.long (lagCut w J (action R (atTable a (F.slice o u.width) p)))
        (lagCut w J U) (fun s => 2*depth w b s) s n x y i := by
  filter_upwards [rung (R := R) B u hw hJ hp ha ho,lag_window hw hJ hn b (2*F.long)]
    with s hs ht n x y i
  unfold actualArms shiftedSum
  refine sum_congr rfl fun d hd => sum_congr rfl fun j hj => sum_congr rfl fun c _ => ?_
  have h₀ : j * F.long + F.long ≤ depth w b s * (2*F.long) + 1 := by
    rw [← Nat.succ_mul]
    refine (Nat.mul_le_mul_right _ (mem_range.mp hj)).trans ?_
    rw [Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.le_succ _
  have hi := (ht _ h₀).1
  rw [hs _ hi d n (Nat.le_of_lt_succ (mem_range.mp hd)) j i c x]
  exact congrArg (_ * ·) (congrArg (fun P : FormalMultilinearSeries ℝ X (X →L[ℝ] (ι → ℝ)) =>
    P (n-d) (fun _ => x) y c) (ite_eq_left hi).symm)

theorem actual_measured (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (he : ∀ n M : ℕ, ∀ᶠ b in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (i : ι),
      |U 0 s n (fun _ => x) y i - actualArms B u R p U (depth w b) s n x y i| ≤
        C * ‖w s ^ M * ‖x‖ ^ n‖ * ‖y‖) :
    Measured l w F.long (level_operator ι)
      (lagCut w J (action R (atTable a (F.slice o u.width) p))) (lagCut w J U) := by
  refine measured_window hw fun n M => ?_
  filter_upwards [he n M] with b hb
  obtain ⟨C,hC,h⟩ := hb
  refine ⟨C,hC,?_⟩
  filter_upwards [both (R := R) (U := U) B u hw hJ hn hp ha ho b,h] with s hs ht x y i
  rw [lagCut_zero,← hs]
  exact ht x y i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Ordinary
end
