module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sample

/-! Cylinder vectors cut out of the actual finite free vacuum.
Their inner products are probabilities under the row's sample law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row)

variable (β : Band)

def sampleAtom (p : Index) {s : Finset Bit} (x : Row s) : Wave.Layer p :=
  if hs : s ⊆ Light.Patch.total p then
    WithLp.toLp 2 fun z => if Wave.restrictBits hs z = x then Wave.full (data (sample β p.2.1)) (Light.Patch.total p) z else 0
  else 0

private theorem sampleAtom_coord (p : Index) {s : Finset Bit} (hs : s ⊆ Light.Patch.total p)
    (x : Row s) (z : Row (Light.Patch.total p)) :
    (sampleAtom β p x).ofLp z = if Wave.restrictBits hs z = x then Wave.full (data (sample β p.2.1)) (Light.Patch.total p) z else 0 := by
  rw [sampleAtom, dite_eq_left hs]

theorem sampleAtom_inner (p : Index) {s t : Finset Bit}
    (hs : s ⊆ Light.Patch.total p) (ht : t ⊆ Light.Patch.total p) (x : Row s) (y : Row t) :
    inner ℂ (sampleAtom β p x) (sampleAtom β p y) =
      ((data (sample β p.2.1)).toMeasure.real (cylinder x ∩ cylinder y) : ℂ) := by
  let ν := data (sample β p.2.1)
  calc
    _ = ∑ z : Row (Light.Patch.total p), (ν.toMeasure.real ((cylinder x ∩ cylinder y) ∩ cylinder z) : ℂ) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro z _
      change inner ℂ ((sampleAtom β p x).ofLp z) ((sampleAtom β p y).ofLp z) = _
      rw [sampleAtom_coord β p hs, sampleAtom_coord β p ht, Light.Plane.cylinder_piece hs ht]
      by_cases hx : Wave.restrictBits hs z = x <;> by_cases hy : Wave.restrictBits ht z = y
      · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (And.intro hx hy), RCLike.inner_apply]
        change (Real.sqrt (UniqueCFT.Entropy.weight ν z) : ℂ) *
          (starRingEnd ℂ) (Real.sqrt (UniqueCFT.Entropy.weight ν z) : ℂ) =
          (UniqueCFT.Entropy.weight ν z : ℂ)
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (weight_nonneg ν z)]
      all_goals simp [hx, hy]
    _ = _ := by
      rw [← Complex.ofReal_sum,
        sum_inter_cylinder ν _ ((measurableSet_cylinder x).inter (measurableSet_cylinder y))]

theorem sampleAtom_orthogonal (p : Index) {s : Finset Bit} (hs : s ⊆ Light.Patch.total p)
    {x y : Row s} (h : x ≠ y) : inner ℂ (sampleAtom β p x) (sampleAtom β p y) = 0 := by
  have hxy : cylinder x ∩ cylinder y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hx, hy⟩
    exact h ((show readPattern s ω = x from hx).symm.trans hy)
  rw [sampleAtom_inner β p hs hs, hxy, measureReal_empty, Complex.ofReal_zero]

theorem sampleAtom_self (p : Index) {s : Finset Bit} (hs : s ⊆ Light.Patch.total p) (x : Row s) :
    inner ℂ (sampleAtom β p x) (sampleAtom β p x) =
      (UniqueCFT.Entropy.weight (data (sample β p.2.1)) x : ℂ) := by
  rw [sampleAtom_inner β p hs hs, Set.inter_self, UniqueCFT.Entropy.weight]

theorem sampleAtom_empty (p : Index) (x : Row ∅) : sampleAtom β p x = Wave.full (data (sample β p.2.1)) (Light.Patch.total p) := by
  ext z
  change (sampleAtom β p x).ofLp z = Wave.full (data (sample β p.2.1)) (Light.Patch.total p) z
  rw [sampleAtom_coord β p (Finset.empty_subset _)]
  exact ite_eq_left (Subsingleton.elim _ _)

theorem sampleAtom_refine (p : Index) {s t : Finset Bit} (hst : s ⊆ t)
    (ht : t ⊆ Light.Patch.total p) (x : Row s) :
    sampleAtom β p x = ∑ z : Row t, if Wave.restrictBits hst z = x then sampleAtom β p z else 0 := by
  ext a
  change (sampleAtom β p x).ofLp a =
    (∑ z : Row t, if Wave.restrictBits hst z = x then sampleAtom β p z else 0).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply, sampleAtom_coord β p (hst.trans ht)]
  let b := Wave.restrictBits ht a
  rw [Finset.sum_eq_single b]
  · change (if Wave.restrictBits hst b = x then Wave.full (data (sample β p.2.1)) (Light.Patch.total p) a else 0) = _
    by_cases hx : Wave.restrictBits hst b = x
    · simp only [hx, ite_true, sampleAtom_coord β p ht, b]
    · simp only [hx, ite_false]
      rfl
  · intro z _ hz
    have hz' : Wave.restrictBits ht a ≠ z := Ne.symm hz
    by_cases hx : Wave.restrictBits hst z = x <;>
      simp [hx, sampleAtom_coord β p ht, hz']
  · simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
