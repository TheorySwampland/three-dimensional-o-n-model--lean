module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Real

@[expose] public section
noncomputable section

/-! Transfer change of base and the measured shift to the columns
restricted at the common graph threshold. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring


open Real (exp log)
open Meet.Weight (actual threshold start)

variable {l : Filter ℕ} {w J : ℕ → ℝ} {k b n N : ℕ}

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {V : ℕ → Family ℕ X (Flow.Column X Y)}
    {v : Family ℕ X X} {d : ℕ → X}

theorem cut_centered (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) {m : ℕ}
    (h : OnWindow l w k n N b (centeredError V d m n)) :
    OnWindow l w k n N b (centeredError (lagCut w J V) d m n) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [lagCut_pair hw hJ hn b 1 V,h] with s hs he x i hi
  obtain ⟨h₀,h₁⟩ := hs i (by simpa using hi.trans (Nat.le_succ _))
  simp only [centeredError,Move.rebase,h₀,h₁]
  exact he x i hi

theorem cut_shift (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w)
    (h : OnWindow l w k n N b (shiftError V v n)) :
    OnWindow l w k n N b (shiftError (lagCut w J V) v n) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [lagCut_pair hw hJ hn b 1 V,h] with s hs he x i hi
  have h₀ := (hs i (by simpa using hi.trans (Nat.le_succ _))).1
  have h₁ := (hs (i+1) (by simpa using Nat.succ_le_succ hi)).2
  simp only [shiftError,Series.chain,Series.product,Move.transfer,h₀,h₁]
  exact he x i hi


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! The last retained arm is at lag depth times the number of
periods. Even its endpoint lies inside the original graph threshold. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring


open Real (exp log)
open Meet.Weight (actual threshold start)

variable {l : Filter ℕ} {w J : ℕ → ℝ} {k b n N : ℕ}

open Finset

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))}

omit [DiscreteMeasurableSpace ι] in
theorem cut_arms (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (b k : ℕ) :
    ∀ᶠ s in l, ∀ (n : ℕ) (x y : X) (a : ι),
      lag_sum k D (lagCut w J V) (depth w b) s n x y a =
        lag_sum k D V (depth w b) s n x y a := by
  filter_upwards [lagCut_pair hw hJ hn b k V] with s hs n x y a
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have he : j*k+k ≤ depth w b s * k + 1 := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right k (mem_range.mp hj)).trans (Nat.le_succ _)
  rw [(hs (j*k+k) he).1]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Read each lag at the one depth already used for the whole moving
table. The first estimate is needed only at the initial scale.
The second compares actual adjacent cell readings before any cutoff. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring


open Real (exp log)
open Meet.Weight (actual threshold start)

variable {l : Filter ℕ} {w J : ℕ → ℝ} {k b n N : ℕ}

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

def rawColumn (w J : ℕ → ℝ)
    (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (i : ℕ) :
    Family ℕ X (Flow.Column X (ι → ℝ)) :=
  fun s => K i (Meet.Weight.actual w J s) s

def RefinedField (l : Filter ℕ) (w J : ℕ → ℝ)
    (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop :=
  ∀ n, ∃ C ≥ (1:ℝ), ∃ c > (0:ℝ), ∃ B ≥ (0:ℝ),
    (∀ ε > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ i : ℕ, Meet.Weight.start C i ≤ Meet.Weight.actual w J s →
      ‖K i (Meet.Weight.start C i) s n‖ ≤ A * exp (ε * Meet.Weight.start C i)) ∧
    ∀ᶠ s in l, ∀ i j : ℕ, Meet.Weight.start C i ≤ j → j < Meet.Weight.actual w J s →
      ‖K i j s n - K i (j+1) s n‖ ≤ B * exp (-c * j)

theorem RefinedField.bound (h : RefinedField l w J K) (hw : PositiveScale l w)
    (hJ : Depth.Common l w J) : Mild l (lagCut w J (rawColumn w J K)) := by
  apply FromRefinement.mild
  intro n
  obtain ⟨C,hC,c,hc,B,hB,hstart,hd⟩ := h n
  refine ⟨C,hC,c,hc,B,hB,fun ε hε => ?_⟩
  obtain ⟨A,hA,he⟩ := hstart ε hε
  refine ⟨A,hA,?_⟩
  filter_upwards [he,hd,(Contact.room hw hJ.nonneg hJ.room).depths C hC] with s hs hh ht i hi
  by_cases ha : (i:ℝ) ≤ Meet.Weight.threshold w J s
  · have h₀ := (Meet.Weight.start_mono hC ha).trans ht
    rw [lagCut,ite_eq_left ha]
    refine ⟨_,?_,hs i h₀⟩
    refine ⟨_,h₀,fun j => K i j s n,rfl,?_,?_⟩
    · rw [rawColumn,sub_self,norm_zero]
      exact mul_nonneg hB (Real.exp_pos _).le
    intro j hj
    exact hh i j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  exact (hi (by rw [lagCut,ite_eq_right ha]; rfl)).elim


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Pass from the measured estimates to finite lag comparison at the
actual common depth. Only the uncut observations occur on the input side. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring


open Real (exp log)
open Meet.Weight (actual threshold start)

variable {l : Filter ℕ} {w J : ℕ → ℝ} {k b n N : ℕ}

variable {ι X : Type} [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {v : Family ℕ X X} {d : ℕ → X}
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {r : ℕ} {F : Flow.Frame κ} {N₀ : Flow.Tuning κ} {o : F.Tables}
    {V : Flow.Family → ℝ} (B : F.Solvable ι N₀ r o V) (u : Flow.Wide)
    {p : Family ℕ X (Table.Map F.Tone)}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}

set_option maxHeartbeats 1500000 in
theorem field_finite (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (hn : (fun s => w (s+1)) =O[l] w) (hp : F.Paid N₀ F.bound)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (hK : RefinedField l w J K)
    (hr : ∀ n N b : ℕ, ∀ᶠ m in atTop, OnWindow l w F.long n N b
      (centeredError (rawColumn w J K) d m n))
    (hs : ∀ n N b : ℕ, OnWindow l w F.long n N b
      (shiftError (rawColumn w J K) v n))
    (he : ∀ n N : ℕ, ∀ᶠ b in atTop,
      ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (i : ι),
        |rawColumn w J K 0 s n (fun _ => x) y i -
          realArm B u p (rawColumn w J K) (depth w b) s n x y i| ≤
            C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖) :
    FiniteLags l w F.long d v (atTable a (F.slice o u.width) p)
      (lagCut w J (rawColumn w J K)) := by
  have hm := hK.bound hw hJ
  refine ⟨lagCut_finite w J (rawColumn w J K),hm,?_,?_,?_,?_⟩
  · intro ε hε n
    obtain ⟨C,hC,h⟩ := hm ε hε n
    exact ⟨C,hC,(Contact.shifted hw hJ le_rfl).eventually h⟩
  · intro n N b
    exact (hr n N b).mono fun _ h => cut_centered hw hJ hn h
  · exact fun n N b => cut_shift hw hJ hn (hs n N b)
  intro n N
  filter_upwards [he n N] with b hb
  obtain ⟨C,hC,h⟩ := hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h,read_poly B u hp ha ho,cut_arms (V := rawColumn w J K)
    (D := atTable a (F.slice o u.width) p) hw hJ hn b F.long] with s h₀ hv hL x y i
  rw [lagCut_zero,hL,hv]
  exact h₀ x y i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
