module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Clip
import Mathlib.Tactic.Ring

/-! Absorb a single Boltzmann factor in the estimate of a variable
input. Its high moments only multiply the error in the stronger norm. -/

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

theorem clipped {u : ℕ → regular hk} {d : ℕ}
    (h : ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ n, moment p (u n) ≤ C * stageWeight d n)
    (k D : ℕ) : ∃ C ≥ (0:ℝ), ∀ n (x : regular hk) (v : ℝ),
    moment 2 x ≤ stageWeight D n * v →
    stageWeight k n * moment 1 (times (u n) x) ≤
      stageWeight (k + (d+1)) n * moment 1 x + C * v := by
  let p := k+d+D
  obtain ⟨C,hC,hg⟩ := grow_raise h p 2 le_rfl
  refine ⟨C,hC,fun n x v hx => ?_⟩
  have he : (stageWeight (d+1) n)^p =
      stageWeight (d*(p+1)) n * stageWeight D n * stageWeight k n := by
    rw [← weight_mul,← weight_mul,stageWeight,stageWeight,← pow_mul]
    congr 1
    dsimp [p]
    ring
  have ht := (clip (weight_nonneg (d+1) n) p (u n) x).trans (add_le_add le_rfl
    (mul_le_mul (hg n) hx (moment_nonneg ..) (mul_nonneg hC (weight_nonneg ..))))
  rw [he] at ht
  let B := stageWeight (d*(p+1)) n * stageWeight D n
  have hb : 0 < B := mul_pos (zero_lt_one.trans_le (weight_one ..))
    (zero_lt_one.trans_le (weight_one ..))
  refine le_of_mul_le_mul_left ?_ hb
  rw [weight_mul]
  dsimp only [B]
  convert ht using 1 <;> ring

structure Tested (f : ℕ → regular hk → regular hk) : Prop where
  high : ∀ p : ℕ, 2 ≤ p → ∃ d : ℕ, ∃ g : regular hk → ℝ, RegularBound g ∧
    ∀ n x, moment p (f n x) ≤ stageWeight d n * g x
  first : Trade (fun n x => moment 1 (f n x))

namespace Tested

variable {f g : ℕ → regular hk → regular hk}

theorem id : Tested (fun _ (x : regular hk) => x) := by
  refine ⟨fun p hp => ⟨0,fun x => moment p x,?_,fun _ _ => by simp [stageWeight]⟩,Trade.initial⟩
  exact ⟨0,p,hp,1,zero_le_one,fun x => (Letter.Center.Test.lp_le hp x).trans_eq (one_mul _).symm⟩

theorem step (hf : Tested f) (e : Estimates hk) (S : ℕ → Finset Site) :
    Tested (fun n x => LocalTest.finite_step e (S n) (f n x)) := by
  refine ⟨fun p hp => ?_,hf.first.mono fun _ _ => moment_step ..⟩
  obtain ⟨d,u,hu,h⟩ := hf.high p hp
  exact ⟨d,u,hu,fun n x => (moment_step ..).trans (h n x)⟩

theorem mul {u : ℕ → regular hk} (hu : Growth u) (hf : Tested f) :
    Tested (fun n x => times (u n) (f n x)) := by
  obtain ⟨d,hd⟩ := hu
  constructor
  · intro p hp
    obtain ⟨D,z,hz,h⟩ := hf.high (2*p) (by omega)
    obtain ⟨C,hC,hg⟩ := hd (2*p) (by omega)
    refine ⟨d+D,_,hz.smul hC,fun n x => ?_⟩
    rw [weight_mul,mul_mul_mul_comm,mul_comm (stageWeight d n)]
    exact (moment_product p _ _).trans (mul_le_mul (hg n) (h n x) (moment_nonneg ..)
      (mul_nonneg hC (weight_nonneg ..)))
  obtain ⟨D,z,hz,hz'⟩ := hf.high 2 le_rfl
  obtain ⟨e,he⟩ := hf.first
  refine ⟨(d+1)+e,fun k => ?_⟩
  obtain ⟨C,hC,hg⟩ := clipped hd k D
  obtain ⟨B,hB,v,hv,h⟩ := he (k+(d+1))
  refine ⟨B,hB,_,hv.add (hz.smul hC),fun n x => ?_⟩
  rw [← Nat.add_assoc,← add_assoc]
  exact (hg n _ _ (hz' n x)).trans (add_le_add (h n x) le_rfl)
end Tested

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
