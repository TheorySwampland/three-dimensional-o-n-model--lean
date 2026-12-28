module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Grid

/-! A common translation of four labels does not change the charge
table on the torus. The resulting volume cutoff is simultaneous in the
choice of the translated window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open Filter NonGaussian Threshold StatisticalMechanics
open PhaseDiagram Susceptibility.Average
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (tilt mean_shift)

variable {h : ℝ} {L : Side}

theorem quartic_shift (hh : 0 ≤ h) (z a b c d : Cube L) :
    quartic (rotor L hh) (z+a) (z+b) (z+c) (z+d) = quartic (rotor L hh) a b c d := by
  let F (σ : Cube L → Spin 2) := XY.re ((XY.point (σ a) ^ 2 * XY.point (σ c) ^ 2) /
    (XY.point (σ b) ^ 2 * XY.point (σ d) ^ 2))
  have hc (i : Cube L) : Continuous fun σ : Cube L → Spin 2 => XY.point (σ i) ^ 2 :=
    (XY.point.continuous.comp (continuous_apply i)).pow 2
  have hf : Continuous F := XY.continuous_re.comp (((hc a).mul (hc c)).div' ((hc b).mul (hc d)))
  rw [quartic,quartic,Rotor.read_spin,Rotor.read_spin,rotor_spin]
  exact mean_shift betaChi (project L) 0 h hf z

theorem all_centres (hh : 0 < h) {B : Finset Site} {l : ℕ} {Q : ℝ}
    (hq : ChargeBound h B l Q) (hQ : 0 < Q) :
    ∀ᶠ L : Side in atTop, ∀ z : Cube L, ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B,
      Spaced l {a,b,c,d} → quartic (rotor L hh.le)
        (z + project L a) (z + project L b) (z + project L c) (z + project L d) ≤ 2 * Q := by
  filter_upwards [periodic_bound hh hq hQ] with L hL z a ha b hb c hc d hd hs
  rw [quartic_shift]
  exact hL a ha b hb c hc d hd hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
