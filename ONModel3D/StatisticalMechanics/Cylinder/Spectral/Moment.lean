module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Weight

/-! The untwisted pairing of a column with its iterate is the moment
appearing in the periodic partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

open FixedCenter.Large

theorem strip_lift (β : ℝ) (n : ℕ) (s : Layer N L) :
    strip N L β n s =
      lift ((Charge.op (law N L) (K N L β) ^ n) (Charge.column (K N L β) s)) := by
  induction n with
  | zero =>
    rw [strip_zero,pow_zero,one_apply_eq_self]
    rfl
  | succ n ih =>
    rw [strip_succ,ih,Vacuum.T_lift,pow_succ',mul_apply_eq_comp]
    rfl

theorem moment_eq (β : ℝ) (n : ℕ) (s : Layer N L) :
    (⟪strip N L β 0 s,strip N L β n s⟫_ℂ).re =
      Charge.moment (law N L) (Charge.op (law N L) (K N L β))
        (Charge.column (K N L β) s) n := by
  rw [strip_lift,strip_lift,pow_zero,one_apply_eq_self,Vacuum.inner_lift]
  rfl

theorem cycle_eq (N L : ℕ+) (β : ℝ) (n : ℕ) :
    (∫ s, ⟪strip N L β 0 s,strip N L β n s⟫_ℂ ∂law N L).re =
      Charge.cycle (law N L) (K N L β) n := by
  have hc : Continuous (fun s => ⟪strip N L β 0 s,strip N L β n s⟫_ℂ) :=
    (continuous_strip N L β 0).inner (continuous_strip N L β n)
  have he := integral_re (Charge.integrable_of_continuous (law N L) hc)
  exact he.symm.trans (integral_congr_ae (ae_of_all _ fun s => moment_eq β n s))

theorem trace_id (N L : ℕ+) (β : ℝ) (hb : 0 < b) (E : ℝ) :
    LinearMap.trace ℂ _ (block (β := β) (Homeomorph.refl (Layer N L))
      (MeasurePreserving.id _) (fun _ _ => rfl) b E) =
    (Module.finrank ℂ (level N L β b E) : ℂ) := by
  have he : block (β := β) (Homeomorph.refl (Layer N L))
      (MeasurePreserving.id _) (fun _ _ => rfl) b E = LinearMap.id := by
    exact LinearMap.ext fun _ => Subtype.ext rfl
  rw [he]
  exact @LinearMap.trace_id ℂ _ (level N L β b E) _ _
    (Module.Free.of_divisionRing ℂ (level N L β b E)) (finite_level N L β hb E)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
