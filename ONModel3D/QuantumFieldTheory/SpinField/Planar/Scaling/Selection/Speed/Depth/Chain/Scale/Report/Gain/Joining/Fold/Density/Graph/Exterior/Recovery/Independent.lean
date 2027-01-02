module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tracker
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The full measured product represents each truncated one to all orders on the selected windows. Every aligned diagonal yields the same result on every finer cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Finset
open Shell (jump)
open scoped Classical Topology

variable (out : Bool)
variable {P X D E : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ} {c : ℕ → ℝ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {Y : Family ℕ X (Both (D →L[ℝ] E))}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

theorem live_represents [CompleteSpace E]
    (hw : PositiveScale l w) (hb : Tendsto b l atTop)
    (hρ : 0 < ρ) (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η)) (hk : 1/2 < σ*η^k)
    (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (ha : BoundedCoeff l A)
    (hA : Aligned l w b m ρ σ A T) (hy : BoundedCoeff l Y) :
    Represents l w γ (Move.read (reduce γ (ρ*η))
      (Series.product (live D η σ out k d L c) A Y))
        (full (motion out w b m k d L c T) (reading η Y)) := by
  refine represents hw hγ.1 fun n M => ?_
  have hq : 0 ≤ costRow η k d L :=
    mul_nonneg (inv_nonneg.mpr (pow_pos (pow_pos hη.1 _) _).le) (norm_nonneg L)
  obtain ⟨C,hC,hp⟩ := product_tail hq (rate_lt hk)
    (live_sum (D := D) hη hσ hk out d L hc) (row_bound hη hσ out k d L hc) ha hy n
  let U := live D η σ out k d L c
  have hbound := Series.bounded U ha hy
  obtain ⟨B,he,ho⟩ := ((cutoff hw (rate_lt hk) hC M).and
    (outside hw hγ hbound n M)).exists
  have hB := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hb
  filter_upwards [hw.pos,hw.large,hB.eventually (eventually_ge_atTop B),he,ho,hp,
    read_partial out hρ hη hσ hγ k d L c hA Y n] with s hs hl ht hh h' hu hv x hx y hy' t
  have h₀ : B * window w s ≤ (b s:ℝ) * window w s :=
    mul_le_mul_of_nonneg_right ht (zero_le_one.trans hl)
  by_cases hi : Inside w b s t
  · rw [← hv x y t hi]
    let J := depth w (b s) s
    let V := ∑ j ∈ range J, row D η σ out k d L c j
    let z := Series.product U A Y s n (fun _ => x) - Series.product V A Y s n (fun _ => x)
    have hz : ‖z‖ ≤ w s^M := by
      refine (hu x J).trans ?_
      exact (mul_le_of_le_one_right
        (mul_nonneg hC (pow_pos (rate_lt hk).1 J).le) (pow_le_one₀ (norm_nonneg x) hx)).trans
          (hh J (h₀.trans (lower_depth w (b s) s)))
    have hr : γ/(ρ*η) ∈ Set.Ioo (0:ℝ) 1 :=
      ⟨div_pos hγ.1 (hγ.1.trans hγ.2),(div_lt_one (hγ.1.trans hγ.2)).mpr hγ.2⟩
    change ‖branch t (reduce γ (ρ*η) (Series.product U A Y s n (fun _ => x))) y -
      branch t (reduce γ (ρ*η) (Series.product V A Y s n (fun _ => x))) y‖ ≤ _
    rw [← _root_.sub_apply,← map_sub,← map_sub]
    refine ((branch t (reduce γ (ρ*η) z)).le_opNorm_of_le hy').trans ?_
    rw [mul_one]
    exact (reduce_cost hγ z t).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)).trans hz)
  rw [full_out out _ _ _ _ _ _ _ _ _ _ _ _ hi,smul_zero,sub_zero]
  refine (ContinuousLinearMap.le_opNorm_of_le _ hy').trans ?_
  rw [mul_one]
  exact (h' x t (h₀.trans_lt (lt_of_not_ge hi))).trans
    (mul_le_of_le_one_right (pow_pos hs _).le (pow_le_one₀ (norm_nonneg x) hx))

end

section

open Filter Meet Network Resolve
open Selection.Path Selection.Path.Series
open scoped Classical Topology

variable (out : Bool)
variable {P Z X D E : Type}
    [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k n : ℕ} {γ η : ℝ}
    {T : Line.Trace X P} {W : Line.Trace X Z}
    {H : E →L[ℝ] E}
    {L : Table.Map P →L[ℝ] E →L[ℝ] E} {M : Table.Map Z →L[ℝ] E →L[ℝ] E}
    {c d : ℕ → ℝ} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {u : ℕ → Signal X D E}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

variable [CompleteSpace E] {r : Weights k γ η}
    {K : ℕ → Table.Map (P × ℕ)} {R : Ledger l w T K r}
    {b' m' : ℕ → ℕ} {g : Filter ℕ}

theorem independent (hw : PositiveScale l w) (hg : g ≤ l)
    (hb : Tendsto b g atTop) (hb' : Tendsto b' g atTop)
    (hR : Tracked R b m) (hR' : ∀ i, Aligned g w b' m' (R i).ρ (R i).σ (R i).table T)
    (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (p : ∀ n, Probe X D n) (hu : ∀ n, Order l w r.rate 0 (u n)) (n : ℕ) :
    Negligible g w r.rate
      (full (motion out w b' m' k d L c T) (chosen p u) n -
       full (motion out w b m k d L c T) (chosen p u) n) := by
  intro a i
  have hw' : PositiveScale g w := ⟨hw.pos.filter_mono hg,hw.zero.mono_left hg⟩
  let Y := assembled p u (r.rate (i+1))
  have hY : BoundedCoeff g Y := fun n =>
    (assembled_bounded p (fun j => (r.interval j).1) hu (i+1) n).mono hg
  have ht := r.interval (i+1)
  have hη : r.rate (i+1) ∈ Set.Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have hγ : r.rate i ∈ Set.Ioo (0:ℝ) ((R i).ρ*r.rate (i+1)) :=
    ⟨(r.interval i).1,(R i).extra⟩
  have hA : BoundedCoeff g (R i).table := fun n => ((R i).bounded n).mono hg
  have hr : Aligned g w b m (R i).ρ (R i).σ (R i).table T :=
    fun n => (hR i n).filter_mono hg
  have h₁ := live_represents out hw' hb (R i).time.1 hη (R i).shell.1 hγ (R i).charge
    d L hc hA hr hY
  have h₂ := live_represents out hw' hb' (R i).time.1 hη (R i).shell.1 hγ (R i).charge
    d L hc hA (hR' i) hY
  have he (j : ℕ) : ∀ᶠ s in g, reading (r.rate (i+1)) Y j s = chosen p u j s :=
    (reading_chosen p (fun j => (r.interval j).1) hu (i+1) j).filter_mono hg
  have h := ((h₁ n).sub (h₂ n) (fun _ => (r.interval i).1)) a
  refine (h.replace (g := full (motion out w b' m' k d L c T) (chosen p u) n -
    full (motion out w b m k d L c T) (chosen p u) n) ?_) 0
  filter_upwards [full_congr (motion out w b m k d L c T) he n,
    full_congr (motion out w b' m' k d L c T) he n] with s hs ht'
  rw [Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,hs,ht',Pi.sub_apply]
  abel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
