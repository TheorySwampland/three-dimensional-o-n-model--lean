module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Label
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Polarization

/-! Iterated columns and their coefficients in each Hilbert eigenspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

/-- The column of a transfer of length n+1. -/
def strip (N L : ℕ+) (β : ℝ) (n : ℕ) (s : Layer N L) : Space N L :=
  (T N L β ^ n) (Vacuum.column N L β s)

theorem continuous_strip (N L : ℕ+) (β : ℝ) (n : ℕ) :
    Continuous (strip N L β n) :=
  (T N L β ^ n).continuous.comp (Vacuum.column N L β).continuous

theorem strip_zero (β : ℝ) (s : Layer N L) :
    strip N L β 0 s = Vacuum.column N L β s := by
  rw [strip,pow_zero,one_apply_eq_self]

theorem strip_succ (β : ℝ) (n : ℕ) (s : Layer N L) :
    strip N L β (n+1) s = T N L β (strip N L β n s) := by
  rw [strip,pow_succ',mul_apply_eq_comp]
  rfl

theorem inner_strip (β : ℝ) (n : ℕ) (s : Layer N L) (z : ℂ) (a : room N L β z) :
    ⟪part β z (strip N L β n s),a⟫_ℂ = z^n * Vacuum.smooth N L β a.val s := by
  rw [part_inner]
  induction n with
  | zero => rw [pow_zero,one_mul,strip_zero,Vacuum.smooth_apply]
  | succ n ih =>
    have he : T N L β a.val = z • a.val := Module.End.mem_eigenspace_iff.mp a.property
    have hs : ⟪T N L β (strip N L β n s),a.val⟫_ℂ =
        ⟪strip N L β n s,T N L β a.val⟫_ℂ := Vacuum.symmetric N L β _ _
    rw [strip_succ,hs,he,inner_smul_right,ih,pow_succ',mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
