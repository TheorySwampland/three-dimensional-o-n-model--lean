module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Test

/-! A single averaged dipole test detects the high-moment norm after bounded approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open Panel (Control polynomial_threshold)
open NonGaussian.Bridge.Arm (readCharge)

/-- For an exterior dipole, the average two-leg test suffices. -/
theorem tested_dipole {ε : ℝ} (hp : 6 ≤ p) (hε : 0 < ε) :
    ∃ δ θ : ℝ, 0 < δ ∧ 0 < θ ∧ ∀ᶠ r : ℕ in atTop,
      ∀ β ν, Row β ν → ∀ u v N, 0 < readCharge ν (dipole u v) → 0 < N →
        Reader β (48*r) (outer ν (dipole u v)) → Strong β p (outer ν (dipole u v)) (48*r) N →
        (r:ℝ) * Thermal.m β ≤ θ → Panel.Small β ν (dipole u v) (12*r) N δ →
        Tested (outer ν (dipole u v)) r (ε*N) := by
  obtain ⟨n,θ,hθ,hn⟩ := near (by decide : 17 ≤ 24) hp (half_pos hε)
  obtain ⟨s,hs,δ,hδ,ht⟩ := polynomial_threshold n (half_pos hε)
  refine ⟨δ,min θ (1/24),hδ,by positivity,?_⟩
  filter_upwards [hn,eventually_ge_atTop s] with r hr hr' β ν hν u v N hv hN hl hb hm hs'
    X hX hx hu
  have ha := hr β ν hν (hm.trans (min_le_left ..))
  have h₀ : 2*(24*r) = 48*r := by omega
  obtain ⟨Y,hY,hy⟩ := ha (outer ν (dipole u v)) N hN.le (by rw [h₀]; exact hl) (by rw [h₀]; exact hb) X hX hx hu
  have hm' := hm.trans (min_le_right ..)
  have ht' : Control β ν (dipole u v) (3*(4*r)) (48*r) N (level β (3*(4*r)) ^ 2) :=
    ⟨hν,hv,by omega,hN,sq_pos_of_pos (level_pos (Length.in_band hν.band) (by omega)),hl,
      fun _ _ h => read_charge hν.pos.le (by omega) (by omega) hN.le hb h⟩
  rw [show 12*r = 3*(4*r) by omega] at hs'
  have hy' := ht β ν u v _ _ _ ht' (by omega) (by push_cast; linarith only [hm']) hs' Y hY
  simpa only [sub_zero] using (abs_sub_le _ _ 0).trans
    ((add_le_add hy (show |outer ν (dipole u v) Y - 0| ≤ ε/2*N by rwa [sub_zero])).trans_eq
      (show N*(ε/2)+ε/2*N = ε*N by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
