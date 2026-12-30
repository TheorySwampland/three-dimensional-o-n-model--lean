module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Linarith

/-! The arclength sweep need only be made for the longest extension
on the unweighted patch. Its short-end error is sent to zero at fixed
source strength before estimating the other bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set StatisticalMechanics
open Loop (Weight)
open Loop.Time
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {η : ℝ × ℝ → ℝ} {F : ℝ → ℝ} {Δ : ℝ}

/-- The pressure bounds for the moving end. The last piece next to
each junction may have an arbitrary source-dependent coefficient. -/
def Swept (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∃ (B C q : ℝ), 0 ≤ C ∧ q ∈ Ioc (0:ℝ) 1 ∧ ∀ᶠ T in atTop, ∃ D : ℝ, ∀ᶠ n : ℕ in atTop,
    ∃ a : ℝ, mass (ξ T) (planeNet G.net) (Loop.arc n) ≤ ENNReal.ofReal a ∧
      Nonempty (Loop.Pressure.Sweep (T ^ (1/(3-Δ))) B C q D (Loop.arc n) a)

theorem Swept.late [TopologicalSpace.SeparableSpace H]
    (h : Swept G ξ F Δ) (hΔ : Δ < 3) (hξ : ∀ T, ‖ξ T‖ = 1) (hM : Seamless (planeNet G.net))
    (hw : Weight η) : Late η G ξ F Δ := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := Refined.Latitude.test_bound hw
  obtain ⟨B,C,q,hC,hq,hs⟩ := h
  let m := fun T : ℝ => T ^ (1/(3-Δ))
  have hm : Tendsto m atTop atTop := tendsto_rpow_atTop (one_div_pos.mpr (sub_pos.mpr hΔ))
  have ht := (Loop.Pressure.tendsto_bulk C).comp hm
  have he := div_pos hε hK
  filter_upwards [hs,hm.eventually_ge_atTop 1,hm.eventually (Loop.Pressure.threshold B),
    ht.eventually_lt_const (half_pos he)] with T hT hT₁ hT₂ hT₃
  obtain ⟨D,hd⟩ := hT
  have hu := (Loop.short_end_tendsto D).eventually_le_const (half_pos he)
  have hi : ∀ᶠ n : ℕ in atTop, Priced (ξ T) (planeNet G.net) η n ε := by
    filter_upwards [hd,hu,eventually_gt_atTop 0] with n hn hs' hn'
    obtain ⟨a,ha,⟨s⟩⟩ := hn
    have hp := Loop.Lattice.angle_pos hn'
    rw [← mul_div_cancel₀ ε hK.ne']
    refine Priced.of_mass (hξ T) hM hw hK.le hk hn' he.le (ha.trans (ENNReal.ofReal_le_ofReal ?_))
    refine (s.bound hT₁ hC hT₂ hq.1 hq.2 hp.le).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    exact (add_le_add hT₃.le hs').trans_eq (add_halves _)
  exact ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually hi).frequently

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

theorem late_of_sweep (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Weight η) (he : OnSource hν hS hp P Swept) : OnSource hν hS hp P (Late η) := by
  intro hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hR
  have he := he hP Δ hs hc t ht hl hz U hu W hW ρ hρ x X r K hD hR
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact he.late (by linarith only [(Sphere.calibrate hν hS hp hP hs).1.2])
    (fun _ => Sphere.vector_norm ..) ⟨q.planar,q.circles⟩ hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
