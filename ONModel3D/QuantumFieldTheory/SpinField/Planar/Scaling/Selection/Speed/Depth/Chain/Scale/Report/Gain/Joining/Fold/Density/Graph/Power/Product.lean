module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Product
import Mathlib.Tactic.Ring

/-! The stationary recurrence on the discounted array is a strict contraction at the reference table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}

def delay (r σ : ℝ) : Grid →L[ℝ] Grid :=
  Flow.pullback (fun b : Axis => (b.1,(),b.2.2-1)) .of_discrete
    (fun b => if b.2.2 = 0 then 0 else σ*r) .of_discrete
    (abs_nonneg (σ*r)) fun b => by
      split
      · rw [abs_zero]
        exact abs_nonneg _
      · exact le_rfl

def act (r σ : ℝ) : ℝ →L[ℝ] Grid →L[ℝ] Grid :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (delay r σ)

theorem delay_zero (r σ : ℝ) (U : Grid) (a : ℤ) :
    delay r σ U (a,(),0) = 0 := zero_mul _

theorem delay_next (r σ : ℝ) (U : Grid) (a : ℤ) (j : ℕ) :
    delay r σ U (a,(),j+1) = σ*r * U (a,(),j) := rfl

theorem act_entry (r σ g : ℝ) (U : Grid) (b : Axis) :
    act r σ g U b = g * delay r σ U b := rfl

theorem delay_norm (r σ : ℝ) : ‖delay r σ‖ ≤ |σ*r| := by
  unfold delay
  exact Flow.pullback_norm _ _ _ _ _ _

theorem unit {g : ℝ} (hr : 0 ≤ r) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hg : r * ‖g‖ < 1) : IsUnit (1 - act r σ g) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  change ‖g • delay r σ‖ < 1
  rw [norm_smul]
  refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (delay_norm r σ) (norm_nonneg g)).trans ?_) hg
  rw [abs_of_nonneg (mul_nonneg hσ.1.le hr),mul_comm ‖g‖]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr hσ.2.le) (norm_nonneg g)

def seed (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) : Grid :=
  Table.ofBound (fun b : Axis => if b.2.2 = 0 then ρ^b.1.natAbs else 0)
    .of_discrete 1 fun b => by
      split
      · rw [Real.norm_of_nonneg (pow_nonneg hρ.1.le _)]
        exact pow_le_one₀ hρ.1.le hρ.2.le
      · rw [norm_zero]
        exact zero_le_one

theorem seed_zero (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (a : ℤ) : seed hρ (a,(),0) = ρ^a.natAbs := rfl

theorem seed_next (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (a : ℤ) (j : ℕ) :
    seed hρ (a,(),j+1) = 0 := rfl

theorem stationary (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    {K : Table.Map (Unit × ℕ)} {g : ℝ} (hK : ∀ j, K ((),j) = (r*g)^j) :
    (1 - act r σ g) (Line.lift Unit hρ hσ K) = seed hρ := by
  refine Table.ext fun ⟨a,_,j⟩ => ?_
  change Line.lift Unit hρ hσ K (a,(),j) - act r σ g (Line.lift Unit hρ hσ K) (a,(),j) = _
  rw [act_entry,Line.lift_apply,hK]
  cases j with
  | zero => rw [seed_zero,delay_zero,mul_zero,sub_zero,pow_zero,mul_one,fee,pow_zero,mul_one]
  | succ j =>
    rw [seed_next,delay_next,Line.lift_apply,hK,pow_succ,fee,fee,pow_succ]
    ring

variable {J : Steps X} {U V A : Family ℕ X Grid}

def initial (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) : Family ℕ X Grid :=
  fun _ => constFormalMultilinearSeries ℝ X (seed hρ)

theorem initial_entry (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (s n : ℕ) (x : X) (b : Axis) :
    initial X hρ s n (fun _ => x) b =
      seed hρ b * constFormalMultilinearSeries ℝ X (1:ℝ) n (fun _ => x) := by
  cases n with
  | zero => exact (mul_one _).symm
  | succ n =>
    rw [initial,constFormalMultilinearSeries_apply_succ,constFormalMultilinearSeries_apply_succ,
      _root_.zero_apply,_root_.zero_apply,mul_zero]
    rfl

theorem times_entry (U V : Family ℕ X Grid) (s n : ℕ) (x : X) (b : Axis) :
    Series.product Flow.times U V s n (fun _ => x) b =
      ∑ i ∈ range (n+1), U s i (fun _ => x) b * V s (n-i) (fun _ => x) b := by
  rw [Series.diag]
  exact map_sum (Table.eval b) _ _

theorem recurrence (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1)
    (hs : ∀ᶠ s in l, Safe r J s)
    (hu : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) J U)
    (hv : Scaled (Safe r J) (Real.sqrt ρ) (Real.sqrt σ) (run r J) V)
    (ha : Scaled (Safe r J) ρ σ (run r J) A) :
    Close l w (A - initial X hρ)
      (Move.read (delay r σ) (Series.product Flow.times U V)) := by
  refine Close.of_eventually ?_
  filter_upwards [hs] with s h n x
  refine Table.ext fun ⟨a,_,j⟩ => ?_
  change A s n (fun _ => x) (a,(),j) - initial X hρ s n (fun _ => x) (a,(),j) =
    delay r σ (Series.product Flow.times U V s n (fun _ => x)) (a,(),j)
  rw [ha s h,initial_entry]
  cases j with
  | zero =>
    rw [seed_zero,delay_zero,fee,pow_zero,mul_one,run,sub_self]
  | succ j =>
    rw [seed_next,zero_mul,sub_zero,delay_next,next_diag,times_entry]
    have hf : fee ρ σ a (j+1) = σ * fee ρ σ a j := by rw [fee,fee,pow_succ]; ring
    rw [hf,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hu s h,hv s h,mul_mul_mul_comm (fee (Real.sqrt ρ) (Real.sqrt σ) a j) _,
      Line.split hρ hσ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
