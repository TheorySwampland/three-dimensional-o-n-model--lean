module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Move
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Letters

@[expose] public section
noncomputable section

/-! The support cutoff can vary with the visit. Only the exponential
growth estimate below has to be uniform in the visit and the lag. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

theorem pack_cut (k : ℕ) (h : ∀ s, ∃ L, ∀ i ≥ L, V i s = 0) :
    ∃ S, Packed k V S := by
  apply pack_series
  intro s n
  obtain ⟨L,hL⟩ := h s
  let f (i : ℕ) := discount k i * ‖V i s n‖
  have hp (i : ℕ) (_ : i ∈ Finset.range L) : 0 ≤ f i :=
    mul_nonneg (discount_pos _ _).le (norm_nonneg _)
  refine ⟨∑ i ∈ Finset.range L, f i,fun i => ?_⟩
  by_cases hi : i < L
  · exact Finset.single_le_sum hp (Finset.mem_range.mpr hi)
  rw [hL i (le_of_not_gt hi)]
  simpa using (Finset.sum_nonneg hp)

theorem price_entry (hk : k ≠ 0) {i : ℕ} {x C : ℝ} (hC : 0 ≤ C)
    (hx : x ≤ C * Real.exp (lag_rate k * i)) :
    discount k i * x ≤ C * 2 := by
  have h : Real.exp (-lag_rate k * i) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lag_rate_pos hk).le) (Nat.cast_nonneg _))
  exact (price_tail hk hC hx).trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right two_pos.le h) hC)

theorem Packed.priced (he : Packed k V S) (hk : k ≠ 0)
    (h : ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i,
      ‖V i s n‖ ≤ C * Real.exp (lag_rate k * i)) : BoundedCoeff l S := by
  apply he.bounded
  intro n
  obtain ⟨C,hC,hb⟩ := h n
  refine ⟨C*2,mul_nonneg hC two_pos.le,?_⟩
  exact hb.mono fun s hs i => price_entry hk hC (hs i)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Apply the same lag discount after translating a coefficient
and after transporting a column by the derivative of the drift. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

variable {X K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X K)} {S : Family ℕ X (Flow.Seq (Flow.Column X K))}

variable {d : ℕ → X} {u : Family ℕ X X} {A : Family ℕ X (X →L[ℝ] X)}

theorem Packed.priced_rebase (he : Packed k V S) (hk : k ≠ 0)
    (h : ∀ n N : ℕ, ∀ᶠ m in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i,
      ‖V i (s+1) n (fun _ => x) - Move.rebase (V i) d m s n (fun _ => x)‖ ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖ * Real.exp (lag_rate k * i)) :
    Translates l w d S (fun s => S (s+1)) := by
  apply he.translated
  intro n N
  filter_upwards [h n N] with m hm
  obtain ⟨C,hC,hb⟩ := hm
  refine ⟨C*2,mul_nonneg hC two_pos.le,?_⟩
  filter_upwards [hb] with s hs x i
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hs x i)).trans_eq (by ring)

theorem Packed.priced_close (he : Packed k V S) (hk : k ≠ 0)
    (h : ∀ n N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i,
      ‖V i s n (fun _ => x) -
        (Move.transfer (fun t => V (i+1) (t+1)) u ⋄ (Series.identity ℕ X X + A))
          s n (fun _ => x)‖ ≤ C * ‖w s ^ N * ‖x‖ ^ n‖ * Real.exp (lag_rate k * i)) :
    Close l w S (Series.apply (step A)
      (Move.transfer (Move.read (advance k) (fun t => S (t+1))) u)) := by
  apply he.close hk
  intro n N
  obtain ⟨C,hC,hb⟩ := h n N
  refine ⟨C*2,mul_nonneg hC two_pos.le,?_⟩
  filter_upwards [hb] with s hs x i
  exact (price_entry hk (mul_nonneg hC (norm_nonneg _)) (hs x i)).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Estimates on the actual lagged columns. The equation for a
finite arm uses only real readings of the individual entries. -/


namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ} {d : ℕ → X} {v : Family ℕ X X}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))}

structure LagEstimates (l : Filter ℕ) (w : ℕ → ℝ) (k : ℕ) (d : ℕ → X) (v : Family ℕ X X)
    (D : Family ℕ X (Table.Map (ℕ × (ι × ι))))
    (V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) : Prop where
  cut : ∀ s, ∃ L, ∀ i ≥ L, V i s = 0
  bound : ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, ‖V i s n‖ ≤ C * Real.exp (lag_rate k * i)
  successor : ∀ n, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i, ‖V i (s+1) n‖ ≤ C * Real.exp (lag_rate k * i)
  rebase : ∀ n N : ℕ, ∀ᶠ m in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i,
    ‖V i (s+1) n (fun _ => x) - Move.rebase (V i) d m s n (fun _ => x)‖ ≤
      C * ‖w s ^ N * ‖x‖ ^ n‖ * Real.exp (lag_rate k * i)
  slide : ∀ n N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x : X) i,
    ‖V i s n (fun _ => x) -
      (Move.transfer (fun t => V (i+1) (t+1)) v ⋄ (Series.identity ℕ X X + derivative v))
        s n (fun _ => x)‖ ≤ C * ‖w s ^ N * ‖x‖ ^ n‖ * Real.exp (lag_rate k * i)
  arms : ∀ n N : ℕ, ∀ᶠ b in atTop,
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (a : ι),
      |V 0 s n (fun _ => x) y a - lag_sum k D V (depth w b) s n x y a| ≤
        C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖

theorem LagEstimates.packed (ha : LagEstimates l w k d v D V)
    (hk : k ≠ 0) (hw : PositiveScale l w) :
    ∃ S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ))), current S = V 0 ∧
      BoundedCoeff l S ∧ BoundedCoeff l (fun n => S (n+1)) ∧
      Translates l w d S (fun n => S (n+1)) ∧
      Close l w S (Series.apply (step (derivative v))
        (Move.transfer (Move.read (advance k) (fun n => S (n+1))) v)) ∧
      FiniteArms l w (level_operator ι) D (track k S 0) (current S) := by
  obtain ⟨S,he⟩ := pack_cut k ha.cut
  exact ⟨S,he.initial,he.priced hk ha.bound,he.next.priced hk ha.successor,
    he.priced_rebase hk ha.rebase,he.priced_close hk ha.slide,he.finite_window hk hw ha.arms⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! From actual scalar lag readings recover one renewal. The same
lag-zero column enters the insertion equation and both corrected
observations, before taking any visiting subsequence. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology

variable {ι κ : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {r : ℕ} {F : Flow.Frame κ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {H Λ : Type*} [NormedAddCommGroup H]
    {u : Flow.Wide} {γ : Flow.Wide}
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {z₀ z : ℕ → Table.Map F.Tone}
    {ρ : ℕ → X →L[ℝ] (Fin r → ℝ)} {Z : X → Table.Map F.Tone}
    {D : Basis (Fin r) ℝ X} {f : Fin r → MvPowerSeries (Fin r) ℂ}
    {h : X → H} {read : Λ → X} {σ : Λ → Λ} {data : B.PeriodData}
    {p : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    [Nonempty κ]
    {U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {a : FormalMultilinearSeries ℝ (Table.Map F.Tone) (Table.Map (ℕ × (ι × ι)))}
    {axis : X ≃L[ℝ] (Fin r → ℝ)}

open Fold

variable {α : Flow.Wide} {q : Family ℕ X (Table.Map F.Tone)}
    {θ : ℝ} {Ω : Type*} {test : Ω → Table.Map F.Tone →L[ℝ] ℝ}
    {W : Table.Map F.Tone → Corrections (Fin r → ℝ) →L[ℝ]
      (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {A : Table.Map F.Tone → (Fin r → ℝ) →L[ℝ] Table.Map F.Tone}
    {K : Family ℕ X ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem renewal_of_lags (hγ : u.val < γ.val)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (h₀ : Z 0 = F.slice o u.width)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hf : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (f i)) = 0)
    (hZ : AnalyticAt ℝ Z 0) (hv : BoundedCoeff l v)
    (hbase : ∀ n, origin (v n) = d n) (hraw : ∀ n, origin (p n) = z₀ n)
    (hc : Residue.Observations l D f w h Z read σ p v ∧
      Adjacent l w d p ∧ Adjacent l w d v)
    (ha : HasFPowerSeriesAt (B.rates u) a (F.slice o u.width))
    (hlag : LagEstimates l w F.long d v (atTable a (F.slice o u.width) p) U)
    (hL : Tendsto (fun n => origin (U 0 n)) l
      (𝓝 (data.column.comp axis.toContinuousLinearMap)))
    (hq : Stronger l w d (F.widen α.val u.val) (F.slice o α.width) (F.slice o u.width) p q)
    (hrows : PeriodRows θ (F.slice o α.width) (F.widen u.val γ.val) test
      ((B.equationAt u).period ∘ F.widen α.val u.val)
      (B.flow u.val γ.val ∘ F.widen α.val u.val) A W)
    (hk : Evaluates l w q A K)
    (hi : Modulo l w v (derivative (Move.read (F.widen u.val γ.val) p))
      (K ⋄ outer_response data.project (U 0))) :
    let C := corrector θ ((B.equationAt u).period ∘ F.widen α.val u.val) W
    let ρ := fun j => data.project.comp (origin (U 0 j))
    let z := fun j => z₀ j + C (origin (q j)) (ρ j (d j))
    Nonempty (Chain.Scale.Cap.Physical.Renewal data u γ.val D f h read σ Z l w z₀ z ρ d) := by
  obtain ⟨S,hS,hs,hn,ht,hturn,hA⟩ := hlag.packed F.long_pos hw
  rw [← hS] at hL hi ⊢
  exact renewal_of_rows hγ hw hd h₀ hz hf hZ hv hbase hraw hc ha hs hn ht hL hturn hA hq hrows hk hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

end
