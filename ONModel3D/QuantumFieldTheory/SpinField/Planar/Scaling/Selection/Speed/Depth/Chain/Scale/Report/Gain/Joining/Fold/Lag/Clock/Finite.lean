module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Arms
import Mathlib.Tactic.Ring

/-! At each retained length the common finite block gives the actual signed samples of the bridge and of the lower Gram. The bound on the length is imposed before taking any quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Move Ordinary
open scoped Topology

namespace Schedule

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    (T : Schedule F)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w J : ℕ → ℝ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))} {d : ℕ → X} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)} {P : Family ℕ X (Flow.Seq (Table.Map F.Tone))}
    {a : FormalMultilinearSeries ℝ T.Input (Ladder κ)}
    {g : FormalMultilinearSeries ℝ T.Input (Dual κ)}
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

local notation "H₀" => Move.read (block (2*F.long) T.cap) P
local notation "base₀" => T.base o u
local notation "A₀" => atTable a base₀ H₀
local notation "G₀" => atTable g base₀ H₀
local notation "D₀" => fun i => Series.product (multiply B) A₀
  (lagCut w J (action R G₀) i)

set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

theorem available (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : Asymptotics.IsBigO l (fun s => w (s+1)) w) (b k C : ℕ) :
    ∀ᶠ s in l, depth w b s * k + C ≤ Meet.Weight.actual w J s := by
  filter_upwards [shared hw hJ hn ((b+1)*k) C,hw.upper_depth b] with s hs he
  refine le_trans (Nat.add_le_add_right ?_ _) hs.1
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k)).trans
    (le_trans ?_ (lower_depth w ((b+1)*k) s))
  push_cast
  exact le_of_eq (by ring)

omit [FiniteDimensional ℝ X] in
private theorem replace {A G H : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : A →L[ℝ] G →L[ℝ] H) (Z : Family ℕ X A) {Q Q' : Family ℕ X G}
    {s : ℕ} (h : Q s = Q' s) :
    Series.product M Z Q s = Series.product M Z Q' s := by
  funext n
  simp only [Series.product,h]


variable (m : Motion l w J (2*F.long) R d v)
    (hp : F.Paid N F.bound)
    (ha : HasFPowerSeriesAt (T.chart o u) a (T.base o u))
    (hg : HasFPowerSeriesAt (T.inverse o u) g (T.base o u))
    (he : Encodes (2*F.long) (lagCut w J (action R p)) P)
    (ho : Tendsto (fun s => origin (Move.read (block (2*F.long) T.cap) P s)) l
      (𝓝 (T.base o u)))

include m hp ha hg he ho

theorem finite (n b : ℕ) :
    ∀ᶠ s in l, ∀ x y i, actualArms B u R p U (depth w b) s n x y i =
      shiftedSum F.long D₀ (lagCut w J U) (fun s => 2*depth w b s) s n x y i := by
  obtain ⟨W,hW,h⟩ := T.reading (X := X) B u hp ha hg
  have hh := visit m.positive m.common m.zero m.follows m.flat he T.cap n
  have hq := past_limit (R := R) m.positive m.common ho (show ∀ᶠ z in 𝓝 base₀, z ∈ W from hW)
  filter_upwards [hh,hq,ho.eventually_mem hW,lag_window m.positive m.common m.next b (2*F.long),
    available m.positive m.common m.next b (2*F.long) T.cap] with s hc hl h₀ hu ht x y i
  unfold actualArms shiftedSum
  refine sum_congr rfl fun r hr => sum_congr rfl fun j hj => sum_congr rfl fun c _ => ?_
  let L := j*F.long+F.long
  have hL : L ≤ depth w b s * (2*F.long) := by
    rw [show L = (j+1)*F.long from (Nat.succ_mul j F.long).symm,← Nat.mul_assoc,
      Nat.mul_comm (depth w b s) 2]
    exact Nat.mul_le_mul_right _ (mem_range.mp hj)
  have hi := (hu L (by omega)).1
  have h₁ : ∀ z (d : T.Index), (H₀ s).partialSum (n+1) z d =
      sample R p s n z (-(d.val:ℤ)) := by
    simpa only [action_zero,Nat.zero_add] using hc 0 (by omega)
  have h₂ := hc L ((Nat.add_le_add_right hL _).trans ht)
  rw [show L = (j+1)*F.long from (Nat.succ_mul j F.long).symm] at h₂
  have hj' := h H₀ (action R H₀ L) s h₀ (hl L hi) n j (sample R p s n)
    h₁ (by rw [show L = (j+1)*F.long from (Nat.succ_mul j F.long).symm]; exact h₂)
    r (Nat.le_of_lt_succ (mem_range.mp hr)) x i c
  have hG : lagCut w J (action R G₀) L s = atTable g base₀ (action R H₀ L) s := by
    rw [lagCut,ite_eq_left hi,action_atTable]
  have hD := replace (multiply B) A₀ hG
  have hU : lagCut w J U L s = U L s := ite_eq_left hi
  rw [hj',← hD]
  change _ * U L s (n-r) (fun _ => x) y c =
    _ * lagCut w J U L s (n-r) (fun _ => x) y c
  rw [hU]
  rfl

end Schedule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
