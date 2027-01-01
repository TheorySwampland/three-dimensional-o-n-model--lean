module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Apply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Intersect the three physical neighborhoods once for each set of
rates. A smaller valid scene then supplies all three comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (probe Window)
open Sampled (Visit)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {O V : Set (FieldLaw 2)} {r : Rates} {K : ℝ}

variable {ho : IsOpen V} {hv : s.F ⊆ V} {z : ℕ → Sample} {u : Ultrafilter ℕ}
    {E : (s.narrow V ho hv).Correction} {y : ℕ → ℝ × ℝ}

theorem close (hr : 0 < r.b_h) (h₁ : ∀ K ≥ (1:ℝ), Wide s O r K)
    {O₂ O₃ : Set (FieldLaw 2)}
    (h₂ : ∀ K ≥ (1:ℝ), CompactSensor s O₂ r K)
    (h₃ : ∀ K ≥ (1:ℝ), CompactGate s O₃ r K) (hO : V ⊆ O ∩ O₂ ∩ O₃) :
    Sampled.Close (s.narrow V ho hv) r := by
  intro E z u v j hj y hy δ hδ
  obtain ⟨K,hK,h⟩ := compact hj hy
  have ha := angular v (hO.trans (inter_subset_left.trans inter_subset_left)) h (h₁ K hK)
  have hn := narrow v (hO.trans (inter_subset_left.trans inter_subset_right)) h hr (h₂ K hK)
  have hc := chord v (hO.trans inter_subset_right) h (h₃ K hK)
  have he := order ha hn hc (fun _ => exp_pos _) hδ
  have hw (i : ℕ) : Sampled.frames (s.narrow V ho hv) E z r i =
      s.frame r (z i).L (z i).R (z i).j := by
    unfold Sampled.frames Lattice.frame Sampled.windows Lattice.limits atStep
    rw [v.power]
    rfl
  have ht (i : ℕ) : Sampled.windows (s.narrow V ho hv) E z r i =
      s.window r (z i).L (z i).R (z i).j := by
    unfold Sampled.windows Lattice.limits atStep
    rw [v.power]
    rfl
  filter_upwards [he] with ε hε
  filter_upwards [hε] with n hn
  filter_upwards [hn] with b hb
  filter_upwards [hb] with i hi
  rw [hw,ht,Function.comp_apply,Final.Scene.size_eq v.power]
  exact hi

theorem weaken {δ C δ' C' : ℝ} (h : s.Room r δ C)
    (hd : δ ≤ δ') (hc : C' ≤ C) : s.Room r δ' C' :=
  ⟨⟨h.exponent.1,h.exponent.2.trans hd⟩,h.width,
    ⟨h.outer.1,h.outer.2.trans (mul_le_mul_of_nonneg_right hd h.exponent.1.le)⟩,
    ⟨h.inner.1,h.inner.2.trans (mul_le_mul_of_nonneg_right hd h.outer.1.le)⟩,
    ⟨h.field.1,h.field.2.trans (mul_le_mul_of_nonneg_right hd h.inner.1.le)⟩,
    ⟨h.sensor.1,h.sensor.2.trans (mul_le_mul_of_nonneg_right hd h.field.1.le)⟩,
    ⟨h.annulus.1,h.annulus.2.trans (mul_le_mul_of_nonneg_right hd h.sensor.1.le)⟩,
    hc.trans h.factor⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
