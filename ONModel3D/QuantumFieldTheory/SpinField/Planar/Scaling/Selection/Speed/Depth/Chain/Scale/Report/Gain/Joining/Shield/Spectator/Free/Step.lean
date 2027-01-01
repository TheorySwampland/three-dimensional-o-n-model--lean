module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import Mathlib.Tactic.Linarith

/-! Continuous finite-site interpolants that agree eventually with each fixed half-open cell test. The one-sided limit includes points exactly on a lower face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

def step (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (1+n*t))

theorem step_exact (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, step n t = if 0 ≤ t then 1 else 0 := by
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    exact .of_forall fun n => by
      rw [step,min_eq_left (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) ht)),
        max_eq_right zero_le_one]
  rw [ite_eq_right ht]
  have hn := neg_pos.mpr (not_le.mp ht)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / -t)] with n h
  have hh := (div_le_iff₀ hn).mp h
  rw [step,max_eq_left ((min_le_right _ _).trans (by linarith only [hh]))]

def window (a : Spacing) (z : Site) (n : ℕ) (x : Point 2) : ℝ :=
  ∏ i, (step n (x i / a.val - z i) - step n (x i / a.val - (z i + 1)))

theorem window_exact (a : Spacing) (z : Site) (x : Point 2) :
    ∀ᶠ n in atTop, window a z n x = if Collision.cell a x = z then 1 else 0 := by
  have h : ∀ᶠ n in atTop, ∀ i,
      step n (x i / a.val - z i) - step n (x i / a.val - (z i + 1)) =
        if Collision.cell a x i = z i then 1 else 0 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [step_exact (x i / a.val - z i),step_exact (x i / a.val - (z i + 1))]
      with n h₁ h₂
    rw [h₁,h₂,Collision.cell]
    simp only [Int.floor_eq_iff,sub_nonneg]
    by_cases h : (z i : ℝ) ≤ x i / a.val
    · by_cases k : (z i : ℝ) + 1 ≤ x i / a.val
      · simp only [h,k,not_lt.mpr k,and_false,↓reduceIte,sub_self]
      simp only [h,k,not_le.mp k,and_self,↓reduceIte,sub_zero]
    have k : ¬ (z i : ℝ) + 1 ≤ x i / a.val :=
      not_le.mpr ((not_le.mp h).trans (lt_add_one _))
    simp only [h,k,false_and,↓reduceIte,sub_self]
  filter_upwards [h] with n hn
  rw [window,Finset.prod_congr rfl (fun i _ => hn i)]
  by_cases he : Collision.cell a x = z
  · simp [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

def partialSpin (a : Spacing) (z : ℝ) (I : Finset Site) (σ : Ω) (v : Fin 2 × Point 2) :=
  if Collision.cell a v.2 ∈ I then z * (σ (Collision.cell a v.2)).val v.1 else 0

def smoothSpin (a : Spacing) (z : ℝ) (I : Finset Site) (n : ℕ) (σ : Ω)
    (v : Fin 2 × Point 2) : ℝ :=
  ∑ y ∈ I, window a y n v.2 * (z * (σ y).val v.1)

theorem smooth_exact (a : Spacing) (z : ℝ) (I : Finset Site) (σ : Ω) (v : Fin 2 × Point 2) :
    ∀ᶠ n in atTop, smoothSpin a z I n σ v = partialSpin a z I σ v := by
  filter_upwards [(Finset.eventually_all I).mpr fun y _ => window_exact a y v.2] with n hn
  rw [smoothSpin,Finset.sum_congr rfl (fun y hy => congrArg (· * _) (hn y hy))]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,partialSpin]

theorem partial_exact (a : Spacing) (z : ℝ) (σ : Ω) (v : Fin 2 × Point 2) :
    ∀ᶠ n in atTop, partialSpin a z (box n) σ v = z * (σ (Collision.cell a v.2)).val v.1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖Collision.cell a v.2‖]
    with n hn
  exact ite_eq_left (mem_box_norm.mpr hn)

theorem smooth_continuous (a : Spacing) (z : ℝ) (I : Finset Site) (n : ℕ) (i : Fin 2) :
    Continuous fun w : Ω × Point 2 => smoothSpin a z I n w.1 (i,w.2) := by
  refine continuous_finsetSum I fun y _ => Continuous.mul ?_ ?_
  · unfold window step
    fun_prop
  exact continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
    (((continuous_apply y).comp continuous_fst).subtypeVal))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
