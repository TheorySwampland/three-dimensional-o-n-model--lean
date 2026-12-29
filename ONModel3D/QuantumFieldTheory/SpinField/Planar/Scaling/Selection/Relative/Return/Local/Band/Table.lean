module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Table
import Mathlib.Logic.Function.DependsOn

/-! Keep only sites in the boxes with a nonzero row. A test of the
whole sampled vector is then one finite letter table and its average
is the physical value of that table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} {l : ι → Fin 2} {f : ι → RealTest}

open StatisticalMechanics (move mem_move)
open UniqueCFT.Observation (integral_finiteLaw)

namespace Signal

variable (s : Signal v l f) (N : ℕ)

def sites : Finset Site :=
  ((box N).filter fun j => ∃ i, s.test i N j ≠ 0).biUnion
    (fun j => move (s.stride • j) (box s.size))

theorem sample_depends : DependsOn (s.sample N) (s.sites N : Set Site) := by
  intro x y h
  funext i
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : s.test i N j.val = 0
  · rw [hj]
    rfl
  apply congrArg (s.test i N j.val)
  funext k
  exact h _ (Finset.mem_biUnion.mpr ⟨j.val,Finset.mem_filter.mpr
    ⟨j.property,i,hj⟩,(mem_move _ _).mpr k.property⟩)

theorem table {T : Finset Site} (hT : s.sites N ⊆ T) (g : (ι → ℝ) → ℝ) :
    ∃ h : (↥T → A) → ℝ, s.expected N g = Low.value v.W T h := by
  have hg : DependsOn (g ∘ s.sample N) (T : Set Site) :=
    fun _ _ h => congrArg g (s.sample_depends N fun j hj => h j (hT hj))
  obtain ⟨h,hh⟩ := dependsOn_iff_exists_comp.mp hg
  refine ⟨h,funext fun ω => ?_⟩
  have he : (fun σ => g (s.sample N σ)) = fun σ => h (T.restrict σ) := hh
  rw [expected,he,← integral_map (Finset.measurable_restrict T).aemeasurable
    (measurable_of_finite h).aestronglyMeasurable,Sensor.given_restrict,
    integral_finiteLaw (fun r => ((UniqueCFT.Report.Law.array
      (fun j : ↥T => v.W.sensor.read ω j)).positive r).le)]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

theorem expected_mem (g : (ι → ℝ) → ℝ) :
    MemLp (s.expected N g) 2 (normalizedLaw Q).toMeasure := by
  obtain ⟨h,hh⟩ := s.table N (Finset.Subset.refl _) g
  rw [hh]
  let T := s.sites N
  have hm : Measurable (Low.value v.W T h) :=
    Finset.measurable_sum _ fun x _ => measurable_const.mul
      (Image.weight_measurable v.W T x)
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ x, |h x|) (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_of_nonneg (Image.weight_bounds v.W _ x ω).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (Image.weight_bounds v.W _ x ω).2

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
