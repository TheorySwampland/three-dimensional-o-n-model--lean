module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Derivative.Match

/-! The attempted derivative has the first descendant exponent. Marked pole agreement kills the entire reading, contradicting the attained strength at its own window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

namespace Derivative

theorem Run.reject {d : Fin 3} {H η c D : ℝ} (w : Run s d K C H η c D)
    (b : Insertion.Base ν S hS p) (he : Dose.Budget.Eliminates ν) (hs : s.Bounds) : False := by
  obtain ⟨u,Q,m,hu,hβ,hμ⟩ := w.tangent b
  obtain ⟨Δ,e,σ,r,⟨h⟩⟩ := Axial.data m d
  have hm : Tendsto (fun i => (u.width i:ℝ) * Thermal.m (m.β i)) atTop (𝓝 0) := by
    rw [hβ]
    exact u.mass hs
  have hg := u.growth
  have hf := u.primary_growth b hs
  rw [← hβ] at hg hf
  have hc := hg.control r hu hm
  have hp := hf.control r hu hm
  rw [add_zero] at hp
  have hz (i) : 32*u.width i ≤ (u.pick i).len ∧ (u.pick i).len ≤ 32*u.width i+1 := by
    rw [Run.width,← mul_assoc,show 32*4 = (128:ℕ) by decide]
    exact ⟨(u.pick i).lower,(u.pick i).upper⟩
  have ht := Axial.at_pole (z := fun i => (u.pick i).len) hu hz d
  have hq := h.descendant he (hc.cost hu) (hp.cost hu)
    (Eventually.of_forall fun i => (u.pick i).real)
    (Eventually.of_forall fun i => (u.pick i).alternating)
    (u := u.site) ht (u.match_pole (m := m) b hs r) (u.match_mark b hs r hu hβ hμ)
  have hh := hq.strong hu hc u.wide hm (by linarith only [r.upper])
    (by norm_num : (0:ℝ) < 1/2)
  rw [hβ] at hh
  obtain ⟨i,hi⟩ := hh.exists
  exact (u.pick i).nonzero hi

end Derivative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
