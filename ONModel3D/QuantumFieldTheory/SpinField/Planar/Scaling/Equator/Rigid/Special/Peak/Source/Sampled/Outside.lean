module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Result
import Mathlib.Tactic.Linarith

/-! Choose the outer exponent from the state before specializing
to the visit, its restricted neighborhood or its scalar law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Final (Scene Rates series)
open Selection.Speed (spacing)
open Equator.Quiet.Profile.Primitive (Family)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem outside (hν : IsFreeBoundaryState betaChi ν) :
    ∃ d ∈ Ioc (0:ℝ) 1, ∀ {hS : IsRawField S} {hp : p ≠ 0} {s : Scene hν hS hp}
      {r : Rates} {δ C₀ : ℝ}, δ ≤ d → 1 ≤ C₀ → s.Room r δ C₀ →
      ∀ {E : s.Correction} {z : ℕ → Sample} {u : Ultrafilter ℕ},
        Visit s E z u → Choice s E z u → Outside s E z u r := by
  obtain ⟨H,hH,h⟩ := Lattice.tails_cut hν
  have hp : 0 < H := by linarith only [hH]
  have hd : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hH])
  refine ⟨H⁻¹,⟨inv_pos.mpr hp,hd⟩,?_⟩
  intro hS hP s r δ C₀ he hc hr E z u v q j hj y hy
  have hδ := he.trans hd
  have ho : H*r.b₄ ≤ r.b := (le_inv_mul_iff₀ hp).mp
    (hr.outer.2.trans (mul_le_mul_of_nonneg_right he hr.exponent.1.le))
  have h₄ := hr.outer.2.trans (mul_le_of_le_one_left hr.exponent.1.le hδ)
  have h₂ := (hr.inner.2.trans (mul_le_of_le_one_left hr.outer.1.le hδ)).trans h₄
  exact h s.R.hk s.R.rotation s.R.planes s.R.params s.R.fast s.R.small
    s.R.gain (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    v.exponent v.family inter_subset_right v.valid v.depth v.rate v.large q.A hr.inner.1 h₂
    hr.width hr.outer.1 ho hr.field.1 (zero_lt_one.trans_le (hc.trans hr.factor))
    j hj y hy (q.separated v hr hδ j hj y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
