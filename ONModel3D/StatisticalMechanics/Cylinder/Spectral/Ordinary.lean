module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Moment

/-! The vacuum-normalized periodic partition is the ordinary heat sum
for every time at least two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

theorem ordinary (hβ : 0 ≤ β) (h : IsVacuumValue N L β b) {m : ℕ} (hm : 2 ≤ m) :
    HasSum (fun E : ℝ => (Module.finrank ℂ (level N L β b E) : ℝ) *
      Real.exp (-(m : ℝ) * E)) (theta N L β b m) := by
  have hs := weighted hβ h.1 0 (m-2) (Homeomorph.refl (Layer N L))
    (MeasurePreserving.id _) (fun _ _ => rfl)
  rw [zero_add, Nat.sub_add_cancel hm] at hs
  have hr := Complex.reCLM.hasSum hs
  simp only [Complex.reCLM_apply, Homeomorph.refl_apply, id_eq,
    ← Complex.ofReal_pow, Complex.div_ofReal_re, cycle_eq] at hr
  unfold theta partition
  refine hr.congr_fun ?_
  intro E
  rw [trace_id N L β h.1, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
