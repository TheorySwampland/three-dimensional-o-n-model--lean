module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Discount
import Mathlib.Tactic.Ring

/-! Read the prefix up to any prescribed order without changing the cut on the moving ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open WordJet (Direction)
open PowerSeries (C coeff)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {J : Steps X} {β : ℝ} {A : Family ℕ X Grid}

abbrev Samples (X : Type) := ℕ → ℕ → X → ℤ → ℕ → Direction

def traceAt (β : ℝ) (T : Samples X) (d : ℕ) : Line.Trace X Unit :=
  fun s n x a _ j => C ((β^j)⁻¹) * ∏ i ∈ range (j+d), T s n x a i

def Follows (l : Filter ℕ) (w : ℕ → ℝ) (J : Steps X) (T : Samples X) : Prop :=
  ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ (x : X) (a : ℤ) (j : ℕ),
    |(a:ℝ)| ≤ B * window w s → (j:ℝ) ≤ B * window w s →
    J a j s i (fun _ => x) = coeff i (T s n x a j)

theorem read_prefix {s n j : ℕ} {a : ℤ} {x : X} (β : ℝ) (t : ℕ → Direction)
    (h : ∀ m < j, ∀ i ≤ n, J a m s i (fun _ => x) = coeff i (t m))
    (i : ℕ) (hi : i ≤ n) :
    run β⁻¹ J a j s i (fun _ => x) = coeff i (C ((β^j)⁻¹) * ∏ m ∈ range j, t m) := by
  induction j generalizing i with
  | zero =>
    rw [run,prod_range_zero,pow_zero,inv_one,map_one,mul_one]
    cases i with
    | zero => rw [PowerSeries.coeff_one,ite_eq_left rfl]; rfl
    | succ i =>
      change constFormalMultilinearSeries ℝ X (1:ℝ) (i+1) (fun _ => x) = _
      rw [PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
      simp only [constFormalMultilinearSeries_apply_succ,_root_.zero_apply]
  | succ j ih =>
    have he : C ((β^(j+1))⁻¹) * (∏ m ∈ range (j+1), t m) =
        C β⁻¹ * (t j * (C ((β^j)⁻¹) * ∏ m ∈ range j, t m)) := by
      rw [prod_range_succ,pow_succ,mul_inv,map_mul]
      ring
    rw [he,next_diag,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine congrArg (β⁻¹ * ·) (sum_congr rfl fun p hp => ?_)
    have hp' := (Nat.le_of_lt_succ (mem_range.mp hp)).trans hi
    rw [h _ (Nat.lt_succ_self _) p hp',
      ih (fun m hm => h m (Nat.lt_succ_of_lt hm)) _ ((Nat.sub_le i p).trans hi)]

theorem reads {T : Samples X} (hs : ∀ᶠ s in l, Safe β⁻¹ J s)
    (ha : Scaled (Safe β⁻¹ J) ρ σ (run β⁻¹ J) A) (ht : Follows l w J T) :
    Line.Reads l w ρ σ A (traceAt β T 0) := by
  intro B
  filter_upwards [hs,ht B] with s h h' n i hi x a p j hp hj
  cases p
  refine (ha s h i (fun _ => x) a j).trans ?_
  refine congrArg (_ * ·) (read_prefix β (T s n x a) ?_ i hi)
  exact fun m hm k hk => h' n k hk x a m hp
    ((Nat.cast_le (α := ℝ) |>.mpr hm.le).trans hj)

variable {D : ℤ → Family ℕ X ℝ}

def time (b : ℤ) (d : ℕ) (a : ℤ) (j : ℕ) : ℤ := a - b - (j:ℤ)*d

def steps (b : ℤ) (d : ℕ) (D : ℤ → Family ℕ X ℝ) : Steps X :=
  fun a j => D (time b d a j)

theorem time_bound (a b : ℤ) (d j : ℕ) :
    (time b d a j).natAbs ≤ a.natAbs + b.natAbs + d*j := by
  rw [time,sub_eq_add_neg,sub_eq_add_neg]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (Int.natAbs_add_le _ _).trans_eq (by rw [Int.natAbs_neg])
  rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_comm]

theorem time_paid (b : ℤ) (d : ℕ) :
    Line.Delay (fun a (_ : Unit) j => time b d a j) :=
  ⟨b.natAbs,d,fun a _ j => time_bound a b d j⟩

theorem follow {T : ℕ → ℕ → X → ℤ → Direction}
    (hw : PositiveScale l w) (b : ℤ) (d : ℕ)
    (ht : ∀ B : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ (x : X) (a : ℤ),
      |(a:ℝ)| ≤ B * window w s → D a s i (fun _ => x) = coeff i (T s n x a)) :
    Follows l w (steps b d D) (fun s n x a j => T s n x (time b d a j)) := by
  intro B
  obtain ⟨C,hC⟩ := (time_paid b d).windowed hw B
  filter_upwards [hC,ht C] with s h hs n i hi x a j ha hj
  exact hs n i hi x (time b d a j) (h a () j ha hj)

private theorem norm_constant (U : FormalMultilinearSeries ℝ X ℝ) :
    ‖U 0‖ ≤ ‖origin U‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun y => ?_
  have he : y = fun _ => 0 := Subsingleton.elim _ _
  rw [he]
  simp [origin]

theorem safe {g : ℝ} (hr : 0 ≤ r) (hg : r * ‖g‖ < 1)
    (hd : Tendsto (fun z : ℕ × ℤ => origin (D z.2 z.1)) (l ×ˢ ⊤) (𝓝 g))
    (b : ℤ) (d : ℕ) : ∀ᶠ s in l, Safe r (steps b d D) s := by
  have h : ∀ᶠ z : ℕ × ℤ in l ×ˢ ⊤, r * ‖origin (D z.2 z.1)‖ < 1 :=
    (hd.norm.const_mul r).eventually (gt_mem_nhds hg)
  obtain ⟨p,hp,u,hu,hh⟩ := eventually_prod_iff.mp h
  filter_upwards [hp] with s hs a j
  exact (mul_le_mul_of_nonneg_left (norm_constant _) hr).trans
    (hh hs (eventually_top.mp hu (time b d a j))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
