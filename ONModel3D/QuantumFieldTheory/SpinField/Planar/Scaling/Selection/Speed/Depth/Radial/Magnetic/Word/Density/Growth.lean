module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Potential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Use a single polynomial degree for every moment of the finite
Boltzmann weight. This degree depends on the formal coefficient only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Reference Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment times)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg moment_zero moment_add moment_product moment_step)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

def Growth (u : ℕ → regular hk) : Prop :=
  ∃ d : ℕ, ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ n, moment p (u n) ≤ C * stageWeight d n

namespace Growth
variable {u v : ℕ → regular hk}

theorem fixed (x : regular hk) : Growth (fun _ => x) :=
  ⟨0,fun p _ => ⟨_,moment_nonneg p x,fun _ => by simp [stageWeight]⟩⟩

theorem zero : Growth (0 : ℕ → regular hk) := fixed 0

theorem add (hu : Growth u) (hv : Growth v) : Growth (u+v) := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨e,he⟩ := hv
  refine ⟨max d e,fun p hp => ?_⟩
  obtain ⟨C,hC,h⟩ := hd p hp
  obtain ⟨D,hD,g⟩ := he p hp
  refine ⟨C+D,add_nonneg hC hD,fun n => ?_⟩
  rw [add_mul]
  exact (moment_add (by omega : 1 ≤ p) _ _).trans (add_le_add
    ((h n).trans (mul_le_mul_of_nonneg_left (weight_le (le_max_left ..) _) hC))
    ((g n).trans (mul_le_mul_of_nonneg_left (weight_le (le_max_right ..) _) hD)))

theorem scale (hu : Growth u) (c : ℝ) : Growth (c • u) := by
  obtain ⟨d,hd⟩ := hu
  refine ⟨d,fun p hp => ?_⟩
  obtain ⟨C,hC,h⟩ := hd p hp
  refine ⟨‖c‖*C,mul_nonneg (norm_nonneg _) hC,fun n => ?_⟩
  rw [Pi.smul_apply,Insertion.moment_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

theorem mul (hu : Growth u) (hv : Growth v) :
    Growth (fun n => times (u n) (v n)) := by
  obtain ⟨d,hd⟩ := hu
  obtain ⟨e,he⟩ := hv
  refine ⟨d+e,fun p hp => ?_⟩
  obtain ⟨C,hC,h⟩ := hd (2*p) (by omega)
  obtain ⟨D,hD,g⟩ := he (2*p) (by omega)
  refine ⟨C*D,mul_nonneg hC hD,fun n => ?_⟩
  rw [weight_mul,mul_mul_mul_comm C D]
  exact (moment_product p _ _).trans
    (mul_le_mul (h n) (g n) (moment_nonneg ..) (mul_nonneg hC (weight_nonneg ..)))

theorem step (hu : Growth u) (e : Estimates hk) (S : ℕ → Finset Site) :
    Growth (fun n => LocalTest.finite_step e (S n) (u n)) := by
  obtain ⟨d,hd⟩ := hu
  refine ⟨d,fun p hp => ?_⟩
  obtain ⟨C,hC,h⟩ := hd p hp
  exact ⟨C,hC,fun n => (moment_step ..).trans (h n)⟩

open Meet.Restart.Layer (potential region region_bound fine_weight potential_close)
open Recovery.Layer.Band.Tree (combine)

theorem field (hh : Homogeneous q) (x : regular hk) :
    Growth (fun n => potential hk n x) := by
  refine ⟨3,fun p hp => ?_⟩
  have hc := (potential_close hk hh x p hp 0).tendsto_atTop_zero
  simp only [stageWeight,pow_zero,one_mul,Pi.sub_apply] at hc
  obtain ⟨B,hB⟩ := hc.bddAbove_range
  let D := 8 * ((width m:ℝ)+m+1)^3 * moment p x
  have hd : 0 ≤ D := mul_nonneg (by positivity) (moment_nonneg ..)
  refine ⟨max B 0+D,add_nonneg (le_max_right ..) hd,fun n => ?_⟩
  let y := region hk hh x (combine n m)
  dsimp only
  rw [add_mul,← sub_add_cancel (potential hk n x) y]
  refine (moment_add (by omega : 1 ≤ p) _ _).trans (add_le_add ?_ ?_)
  · exact (hB (Set.mem_range_self n)).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_max_right ..) (weight_one ..)))
  refine (region_bound hk hh x _ p hp).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fine_weight m n) (by norm_num : (0:ℝ) ≤ 8))
    (moment_nonneg ..)).trans_eq ?_
  unfold D
  ring

variable {ι : Type} [DecidableEq ι]
open Reference.Action (Series)

theorem boltzmann (hh : Homogeneous q) (e : Estimates hk)
    (x : Series ι (regular hk)) (hx : Series.term 0 x = 0) (d : ι →₀ ℕ) :
    Growth (fun n => (LocalTest.weight_box e x hx n).entry d) :=
  LocalTest.boltzmann_induction e (fun n d => potential hk n (Series.term d x))
    (fun _ => by rw [hx,Meet.Restart.Layer.potential_zero]) (fun _ => Growth)
    (fixed _) (fun _ => zero) (fun _ _ _ => add) (fun _ _ _ _ => mul)
    (fun _ c _ h => h.scale c) (fun _ => field hh _) d

end Growth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
