module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Harmonic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Order

/-! Move a displacement to the first coordinate axis. Zero-level
coordinate mirrors remove signs. Two diagonal mirrors then transfer
the last two coordinates to the first, preserving the one-norm.
This argument applies equally to the first and second harmonic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection diagonalReflection)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

theorem harmonic_mirrorOrder (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) : HasMirrorOrder (harmonic ν n) := by
  intro d k hL x hs
  have h := harmonic_same_side hβ hν hn (latticeFold d k) hL (u := 0) (v := x) hs
  simpa only [latticeFold,zero_sub,harmonic_neg hβ hν] using h

theorem harmonic_reflect_zero (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) (i : Fin 3) :
    harmonic ν n (axisReflection i 0 x) = harmonic ν n x :=
  (harmonic_mirrorOrder hβ hν hn).reflect_zero x i

theorem harmonic_abs (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) :
    harmonic ν n (fun i => |x i|) = harmonic ν n x :=
  (harmonic_mirrorOrder hβ hν hn).abs_coord x

theorem harmonic_transfer (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (i j : Fin 3) (hij : i ≠ j) (x : Site)
    (hi : 0 ≤ x i) (hj : 0 ≤ x j) :
    harmonic ν n (diagonalReflection i j (-1) (x i) x) ≤ harmonic ν n x :=
  (harmonic_mirrorOrder hβ hν hn).transfer i j hij x hi hj

theorem harmonic_one_norm (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (x : Site) :
    harmonic ν n (Pi.single 0 ((∑ i, (x i).natAbs : ℕ) : ℤ)) ≤ harmonic ν n x :=
  (harmonic_mirrorOrder hβ hν hn).one_norm x

theorem harmonic_axis_le (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) {r : ℕ} {x : Site} (h : (∑ i, (x i).natAbs) ≤ r) :
    harmonic ν n (Pi.single 0 (r : ℤ)) ≤ harmonic ν n x :=
  (harmonic_mirrorOrder hβ hν hn).axis_le h

theorem kernel_axis_le [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) {u : ℕ} {z : Site}
    (h : (∑ i, (z i).natAbs) ≤ u) : kernel ν (Pi.single 0 (u : ℤ)) ≤ kernel ν z :=
  harmonic_axis_le Threshold.beta_pos.le hν (.inr rfl) h

theorem twoPoint_axis_le [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) {u : ℕ} {z : Site}
    (h : (∑ i, (z i).natAbs) ≤ u) : twoPoint ν (Pi.single 0 (u : ℤ)) ≤ twoPoint ν z := by
  simpa only [harmonic_one] using harmonic_axis_le Threshold.beta_pos.le hν (.inl rfl) h

theorem axial_le_kernel [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (x : Site) :
    axial ν (∑ i, (x i).natAbs) ≤ kernel ν x := kernel_axis_le hν le_rfl

theorem kernel_bounds [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν) (x : Site) :
    axial ν (∑ i, (x i).natAbs) ≤ kernel ν x ∧
      kernel ν x ≤ axial ν (Finset.univ.sup fun i => (x i).natAbs) :=
  ⟨axial_le_kernel hν x,kernel_le_axial_sup hν x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
