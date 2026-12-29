module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event

/-! # Cylinder vectors in the finite plane sample -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open MeasureTheory UniqueCFT.Entropy
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Row)

def sampleAtom (p : Index) {s : Finset Bit} (x : Row s) : Wave.Layer p :=
  if hs : s ⊆ Patch.total p then
    WithLp.toLp 2 fun z => if Wave.restrictBits hs z = x then Wave.state.val p z else 0
  else 0

private theorem sampleAtom_coord (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p)
    (x : Row s) (z : Row (Patch.total p)) :
    (sampleAtom p x).ofLp z = if Wave.restrictBits hs z = x then Wave.state.val p z else 0 := by
  rw [sampleAtom, dite_eq_left hs]

private theorem cylinder_piece {s t u : Finset Bit} (hs : s ⊆ u) (ht : t ⊆ u)
    (x : Row s) (y : Row t) (z : Row u) :
    (cylinder x ∩ cylinder y) ∩ cylinder z =
      if Wave.restrictBits hs z = x ∧ Wave.restrictBits ht z = y then cylinder z else ∅ := by
  ext ω
  by_cases hω : ω ∈ cylinder z
  · have hz : readPattern u ω = z := hω
    have hx : ω ∈ cylinder x ↔ Wave.restrictBits hs z = x := by
      change Wave.restrictBits hs (readPattern u ω) = x ↔ _
      rw [hz]
    have hy : ω ∈ cylinder y ↔ Wave.restrictBits ht z = y := by
      change Wave.restrictBits ht (readPattern u ω) = y ↔ _
      rw [hz]
    by_cases h : Wave.restrictBits hs z = x ∧ Wave.restrictBits ht z = y <;>
      simp [hω, hx, hy, h]
  · split_ifs <;> simp [hω]

theorem sampleAtom_inner (p : Index) {s t : Finset Bit}
    (hs : s ⊆ Patch.total p) (ht : t ⊆ Patch.total p) (x : Row s) (y : Row t) :
    inner ℂ (sampleAtom p x) (sampleAtom p y) =
      ((data (sample p.2.1)).toMeasure.real (cylinder x ∩ cylinder y) : ℂ) := by
  let ν := data (sample p.2.1)
  calc
    _ = ∑ z : Row (Patch.total p), (ν.toMeasure.real ((cylinder x ∩ cylinder y) ∩ cylinder z) : ℂ) := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro z _
      change inner ℂ ((sampleAtom p x).ofLp z) ((sampleAtom p y).ofLp z) = _
      rw [sampleAtom_coord p hs, sampleAtom_coord p ht, cylinder_piece hs ht]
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

theorem sampleAtom_orthogonal (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p)
    {x y : Row s} (h : x ≠ y) : inner ℂ (sampleAtom p x) (sampleAtom p y) = 0 := by
  have hxy : cylinder x ∩ cylinder y = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hx, hy⟩
    exact h ((show readPattern s ω = x from hx).symm.trans hy)
  rw [sampleAtom_inner p hs hs, hxy, measureReal_empty, Complex.ofReal_zero]

theorem sampleAtom_self (p : Index) {s : Finset Bit} (hs : s ⊆ Patch.total p) (x : Row s) :
    inner ℂ (sampleAtom p x) (sampleAtom p x) =
      (UniqueCFT.Entropy.weight (data (sample p.2.1)) x : ℂ) := by
  rw [sampleAtom_inner p hs hs, Set.inter_self, UniqueCFT.Entropy.weight]

theorem sampleAtom_empty (p : Index) (x : Row ∅) : sampleAtom p x = Wave.state.val p := by
  ext z
  change (sampleAtom p x).ofLp z = Wave.state.val p z
  rw [sampleAtom_coord p (Finset.empty_subset _)]
  exact ite_eq_left (Subsingleton.elim _ _)

theorem sampleAtom_refine (p : Index) {s t : Finset Bit} (hst : s ⊆ t)
    (ht : t ⊆ Patch.total p) (x : Row s) :
    sampleAtom p x = ∑ z : Row t, if Wave.restrictBits hst z = x then sampleAtom p z else 0 := by
  ext a
  change (sampleAtom p x).ofLp a =
    (∑ z : Row t, if Wave.restrictBits hst z = x then sampleAtom p z else 0).ofLp a
  rw [WithLp.ofLp_sum, Finset.sum_apply, sampleAtom_coord p (hst.trans ht)]
  let b := Wave.restrictBits ht a
  rw [Finset.sum_eq_single b]
  · change (if Wave.restrictBits hst b = x then Wave.state.val p a else 0) = _
    by_cases hx : Wave.restrictBits hst b = x
    · simp only [hx, ite_true, sampleAtom_coord p ht, b]
    · simp only [hx, ite_false]
      rfl
  · intro z _ hz
    have hz' : Wave.restrictBits ht a ≠ z := Ne.symm hz
    by_cases hx : Wave.restrictBits hst z = x <;>
      simp [hx, sampleAtom_coord p ht, hz']
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
