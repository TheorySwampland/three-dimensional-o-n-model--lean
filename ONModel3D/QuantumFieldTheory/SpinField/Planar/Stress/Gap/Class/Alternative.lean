module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier

/-!
# The remaining primary alternatives

The lattice polarization and the flux unitarity bounds leave only
the harmonic endpoints and the conserved spin-two endpoint.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

variable {c : Part} {m : ℕ}

namespace Class

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

def Endpoint (m : ℕ) (d : ℝ) : Prop :=
  (m = 0 ∧ (d = 0 ∨ d = 1/2)) ∨ (m = 1 ∧ d = 1)

theorem alternative (hb : A.Radial B) (h : A.Law)
    (hp : A.Primary d x) (hx : x ≠ 0) (hs : A.Spin m x)
    (ht : Tier.Target c m (3 - d)) (hd : d ≤ 3) :
    (Endpoint m d ∧ A.laplace x = 0) ∨ (m = 4 ∧ d = 3) := by
  have hm := hb.spin_ceiling h hp hx hs hd
  interval_cases m
  · left
    by_cases h₀ : d = 0
    · subst d
      exact ⟨.inl ⟨rfl, .inl rfl⟩, by simp only [Action.laplace, hb.zero_translation h hp,
        map_zero, Finset.sum_const_zero]⟩
    have hsc := hb.scalar_of_spin_zero h hs
    have he : d = 1/2 := by linarith only [ht.scalar, hb.scalar_bound h hp hx hsc h₀]
    subst d
    exact ⟨.inl ⟨rfl, .inr rfl⟩, hb.laplace_zero h hp hsc⟩
  · left
    have he : d = 1 := by linarith only [ht.spinor, hb.spinor_bound h hp hx hs]
    subst d
    exact ⟨.inr ⟨rfl, rfl⟩, hb.spinor_laplace h hp hs⟩
  · have hh := hb.spin_bound h hp hx hs (by decide)
    norm_num at hh
    linarith only [ht.vector, hh]
  · have hh := hb.spin_bound h hp hx hs (by decide)
    norm_num at hh
    linarith only [ht.half, hh]
  · have hh := hb.spin_bound h hp hx hs (by decide)
    norm_num at hh
    exact .inr ⟨rfl, by linarith only [hd, hh]⟩

end Class

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
