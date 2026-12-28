module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Standard

/-! Lattice inputs to the panel scale selection. The same free state
provides both the critical cylinder and the two-charge susceptibility.
All scale choices precede the field and the public position sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open NonGaussian Filter

variable {ν : State}

theorem growth_of_contact (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hb : Record.Contact.Bounds ν) : ∃ α C : ℝ, Growth ν α C := by
  obtain ⟨δ,A,hδ,hA,hy⟩ := hb.charge
  exact growth hν ht hδ hA (fun j => hy (2^j))

theorem growth_of_root (hν : IsFreeBoundaryState betaChi ν)
    (hs : Current.Twist.Row.SingleRoot ν) (hb : Record.Contact.Bounds ν) :
    ∃ α C : ℝ, Growth ν α C :=
  growth_of_contact hν (Current.Twist.bounded_of_contact hν hs hb) hb

/-- Fix an arbitrarily fine mesh before taking the large ratio limit.
The parameters K, U, A and T may depend on that fixed mesh. -/
theorem scales (hν : IsFreeBoundaryState betaChi ν) (hs : Current.Twist.Row.SingleRoot ν)
    (hb : Record.Contact.Bounds ν) :
    ∃ α C : ℝ, Growth ν α C ∧ ∀ b : ℝ, 0 < b → ∃ J : ℕ,
      0 < step J ∧ step J ≤ b ∧ step J ≤ epsilon α ∧
      ∀ K U A T : ℝ, ∀ᶠ N : ℝ in atTop, ∀ R j p : ℕ,
        ratio R j = N → 1 ≤ p → N^(4*p) ≤ R → ∃ f, Setup ν α C K U A T R j J f := by
  obtain ⟨α,C,h⟩ := growth_of_root hν hs hb
  refine ⟨α,C,h,fun b hb => ?_⟩
  obtain ⟨J,hh,hf⟩ := step_exists (lt_min hb (epsilon_pos h.pos))
  exact ⟨J,hh,(le_min_iff.mp hf).1,(le_min_iff.mp hf).2,h.setup hh (le_min_iff.mp hf).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
