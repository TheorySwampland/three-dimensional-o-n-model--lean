module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Sample

/-! Compact magnetic tests in the open future give bounded future readings
on the lattice, including after spatial translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element

open Critical MeasureTheory Filter StatisticalMechanics CenterPlane NonGaussian
open Stiffness.Markov (upper)
open Axis.Purity.Insert (Grid)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded)
open Planar.Recovery.Strong.Magnetic (info)
open Planar.Stress.Fixed.Construction (continuous_raw_compact)
open Planar.Recovery.Plane.Cone.Position (offset)
open Equator.Plane.Bridge (place_zero)

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)

def tests (l : Fin m → Fin 2) (f : Fin m → RealTest) : Fin m → SpinTest 2 :=
  fun i => componentTest (l i) (f i)

def step (t : ℕ → ℝ) (z : ℂ) (i : ℕ) : Site := Equator.Plane.place (offset t z i)

theorem step_zero (t : ℕ → ℝ) (z : ℂ) (i : ℕ) : step t z i 0 = 0 := place_zero _

def reading (z : ℂ) (l : Fin m → Fin 2) (f : Fin m → RealTest) (i : ℕ) : SpinConfiguration 2 → ℂ :=
  (evaluate (tests l f) ∘ sample g i) ∘ shift (step t z i)

variable (l : Fin m → Fin 2) {f : Fin m → RealTest}
    (hc : ∀ j, HasCompactSupport ⇑(f j)) (hp : ∀ j x, x ∈ tsupport ⇑(f j) → 0 < x 0)

private theorem test_support (j : Fin m) : tsupport ⇑(tests l f j) ⊆ tsupport ⇑(f j) :=
  tsupport_comp_subset (g := fun s : ℝ => s • EuclideanSpace.single (l j) (1 : ℝ)) (zero_smul _ _) (f j)

include hc

theorem test_bound (i : ℕ) : Bounded (evaluate (tests l f) ∘ sample g i) := by
  have hm : Continuous (evaluate (tests l f) ∘ sample g i) := by
    apply Complex.continuous_ofReal.comp
    refine continuous_finsetProd _ fun j _ => ?_
    exact continuous_const.mul (continuous_raw_compact g.raw (g.a i)
      ((hc j).of_isClosed_subset (isClosed_tsupport _) (test_support l j)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hm.continuousOn
  exact ⟨C, fun σ => hC σ (Set.mem_univ _)⟩

theorem reading_bound (z : ℂ) (i : ℕ) : Bounded (reading g z l f i) :=
  (test_bound g l hc i).comp _

include hp

theorem test_future (i : ℕ) :
    Measurable[observed 2 (upper 0 0)] (evaluate (tests l f) ∘ sample g i) := by
  let F (w : Field 2) : ℝ := ∏ j, w (tests l f j)
  have hm : Measurable[info future] F := by
    refine Finset.measurable_prod _ fun j _ => ?_
    exact Planar.Recovery.Strong.Magnetic.evaluate
      ((hc j).of_isClosed_subset (isClosed_tsupport _) (test_support l j))
      ((test_support l j).trans (hp j))
  exact Complex.continuous_ofReal.measurable.comp
    (Planar.Recovery.Plane.Sample.upper g.raw (probeUnit ν g.F g.p) (g.a i) hm).measurable

theorem reading_future (z : ℂ) (i : ℕ) : Measurable[observed 2 (upper 0 0)] (reading g z l f i) := by
  have hm := test_future g l hc hp i
  apply measurable_observed ((hm.mono (observed_le 2 _) le_rfl).comp (continuous_shift _).measurable)
  intro σ τ he
  apply dependsOn_of_observed hm
  intro x hx
  apply he
  change 0 ≤ (step t z i + x) 0
  rw [Pi.add_apply, step_zero, zero_add]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element
end
