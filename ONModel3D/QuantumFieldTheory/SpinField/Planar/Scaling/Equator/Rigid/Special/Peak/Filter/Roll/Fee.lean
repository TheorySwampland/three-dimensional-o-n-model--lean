module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Read
import Mathlib.Tactic.Linarith

/-! Common prediction budgets for a scalar and its three scaled
first differences. Centering may be postponed until the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll

open Filter Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (step step_mem add_mem negative_mem InBox)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_zero shift_smul shift_sub shift_shift shift_comm)
open scoped Topology

variable {ν : Grid.Law} {s U : ℝ} {X Y : Observable} {r m n l : ℕ} {k i : Fin 3}

open Thermal.Exclusion.Detection.Mixing (Priced)

structure Fee (s U : ℝ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box ⌊s/4⌋₊ : Set Site)
  price : prediction X ⌊s⌋₊ ≤ U
  slope : ∀ i, prediction (grad s X i) ⌊s⌋₊ ≤ U

variable {V : ℝ}

theorem Fee.zero (s : ℝ) : Fee s 0 0 := by
  have hz : prediction 0 ⌊s⌋₊ = 0 := by
    simpa only [zero_smul,abs_zero,zero_mul] using prediction_smul 0 0 ⌊s⌋₊
  refine ⟨.of_continuous continuous_const,fun _ _ _ => rfl,hz.le,fun _ => ?_⟩
  rw [grad_zero,Pi.zero_apply,hz]

theorem Fee.mono (h : Fee s U X) (hle : U ≤ V) : Fee s V X :=
  ⟨h.bounded,h.support,h.price.trans hle,fun i => (h.slope i).trans hle⟩

theorem Fee.smul (h : Fee s U X) (c : ℝ) : Fee s (|c| * U) (c • X) := by
  refine ⟨h.bounded.smul _,fun _ _ he => congrArg (c • ·) (h.support he),?_,fun i => ?_⟩
  · rw [prediction_smul]
    exact mul_le_mul_of_nonneg_left h.price (abs_nonneg _)
  rw [grad_smul,Pi.smul_apply,prediction_smul]
  exact mul_le_mul_of_nonneg_left (h.slope i) (abs_nonneg _)

theorem Fee.add (h : Fee s U X) (k : Fee s V Y) : Fee s (U+V) (X+Y) := by
  refine ⟨h.bounded.add k.bounded,fun _ _ he => congrArg₂ (·+·) (h.support he) (k.support he),
    (prediction_add_le h.bounded k.bounded _).trans (add_le_add h.price k.price),fun i => ?_⟩
  rw [grad_add,Pi.add_apply]
  exact (prediction_add_le (grad_bounded h.bounded _ _) (grad_bounded k.bounded _ _) _).trans
    (add_le_add (h.slope i) (k.slope i))

theorem Fee.scalar_box (h : Fee s U X) (hs : 0 ≤ s) : DependsOn X (box ⌊s⌋₊ : Set Site) :=
  dependsOn_box_mono (Nat.floor_mono (by linarith : s/4 ≤ s)) h.support

theorem Fee.gradient_box (h : Fee s U X) (hs : 2 ≤ s) (i : Fin 3) :
    DependsOn (grad s X i) (box ⌊s⌋₊ : Set Site) := by
  have hz : ⌊s/4⌋₊+1 ≤ ⌊s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hs,Nat.floor_le (by linarith : 0 ≤ s/4)]
  have hb := Displacement.inBox_bounded (StatisticalMechanics.PhaseDiagram.XY.freeState betaChi)
    h.bounded h.support
  have hc := (hb.central Threshold.free_at_chi i).smul s
  exact dependsOn_box_mono hz hc.dependsOn

theorem Fee.total (h : Fee s U X) : prediction X ⌊s⌋₊ + WallFilter.m s (grad s X) ≤ 4*U := by
  have hm : WallFilter.m s (grad s X) ≤ ∑ _i : Fin 3, U :=
    Finset.sum_le_sum fun i _ => h.slope i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hm
  linarith only [hm,h.price]

variable {u : Filter ℕ} {R : ℕ → ℝ} {Z : ℕ → Observable}

theorem priced (hs : Tendsto R u atTop) (hz : ∀ᶠ n in u, Fee (R n) U (Z n)) :
    Priced u (fun n => ⌊R n⌋₊) Z U := by
  filter_upwards [hs.eventually_ge_atTop 0,hz] with n hn h
  exact ⟨h.bounded,h.scalar_box hn,h.price⟩

theorem gradient_priced (hs : Tendsto R u atTop) (hz : ∀ᶠ n in u, Fee (R n) U (Z n)) (i : Fin 3) :
    Priced u (fun n => ⌊R n⌋₊) (fun n => grad (R n) (Z n) i) U := by
  filter_upwards [hs.eventually_ge_atTop 2,hz] with n hn h
  exact ⟨grad_bounded h.bounded _ _,h.gradient_box hn i,h.slope i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Roll
end
