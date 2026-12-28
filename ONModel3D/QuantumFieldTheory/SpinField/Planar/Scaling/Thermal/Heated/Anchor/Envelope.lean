module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! Critical domination of all fixed-dose rows. The critical grid
controls the Wick sum with its pair distances kept separate, even
when the heated correlation length is short compared to the mesh
index. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Filter MeasureTheory NonGaussian Set StatisticalMechanics.PhaseDiagram
open Collision (State cell)
open QFTInfra.Foundation (Config)
open Reheat.Integral (edge pairs wick sample tests compact envelope)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q η : ℝ}
    {u : ℕ → ℕ} {P Q : FieldLaw 2} {n : ℕ} {f : Fin n → RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hg : Equator.Rigid.Growth ν η) (h : HeatedLimit ν S p T q u Q P)

include hν hS hp hg

theorem bound : ∃ B > (0:ℝ), ∀ᶠ i in atTop,
    ∀ n : ℕ, ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      |sample (band T q u i) (mesh u h.pos i) (unit ν S p u h.pos i) l x| ≤
        pairs (edge B) Finset.univ x := by
  obtain ⟨B,hB,hh⟩ := hg.grid hν hS hp h.pos h.strict.tendsto_atTop h.critical.1
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with i hi n l x hx
  refine wick (band T q u i) (unit ν S p u h.pos i) l (cell (mesh u h.pos i) ∘ x)
    (fun k j => edge B (x k,x j)) (by intros; unfold edge; positivity) ?_
  intro k j hkj
  have hs := (le_abs_self _).trans (hi (x j) (x k) (hx.ne hkj.symm))
  rw [norm_sub_rev] at hs
  refine le_trans ?_ hs
  let β := band T q u i
  have hb := Length.in_band β.property
  have hu (t : Site) : twoPoint (XY.freeState β) t ≤ twoPoint ν t := by
    rw [StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi]
    exact StatisticalMechanics.PhaseDiagram.Threshold.free_twoPoint_mono hb.1.le hb.2 t
  exact mul_le_mul_of_nonneg_left (hu _) (sq_nonneg _)

theorem dominated (hf : ∀ j, HasCompactSupport ⇑(f j)) :
    ∃ D : Config 2 n → ℝ, Integrable D ∧ ∀ᶠ i in atTop,
      ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
        ‖sample (band T q u i) (mesh u h.pos i) (unit ν S p u h.pos i) l x *
          tests (mesh u h.pos i) f x‖ ≤ D x := by
  obtain ⟨B,hB,hb⟩ := bound hν hS hp hg h
  obtain ⟨K,A,hK,hp,hA,ha⟩ := compact hf
  have ht : Vanishing (mesh u h.pos) := vanishing_reciprocal h.strict h.pos
  refine ⟨_,(envelope hK hp n B).mul_const A,?_⟩
  filter_upwards [hb,Tendsto.eventually_le_const zero_lt_one ht] with i hi hi' l x hx
  have hv := (abs_nonneg _).trans (hi n l x hx)
  rw [Real.norm_eq_abs,abs_mul]
  by_cases he : tests (mesh u h.pos i) f x = 0
  · rw [he,abs_zero,mul_zero]
    refine mul_nonneg ?_ hA
    by_cases hs : x ∈ Reheat.Integral.box K n
    · rwa [indicator_of_mem hs]
    rw [indicator_of_notMem hs]
  rw [indicator_of_mem ((ha _ hi' x).2 he)]
  exact mul_le_mul (hi n l x hx) (ha _ hi' x).1 (abs_nonneg _) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
