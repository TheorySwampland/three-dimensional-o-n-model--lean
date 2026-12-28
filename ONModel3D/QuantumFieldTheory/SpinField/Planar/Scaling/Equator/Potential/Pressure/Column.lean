module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Measurement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pressure.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Observation

/-! The cap experiment on one physical column, before choosing the
intrinsic additive constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

namespace Pressure

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {M U : ℝ → ℝ → ℝ → ℝ}
  {b t : ℕ → ℝ} {B C : ℝ} {W : ℕ → ℝ → ℝ → ℝ} {G : ℕ → ℝ → ℝ}
  {P : FieldLaw 2} {A : Shoulder}

/-- Form the contact measurement at the original lattice radii on a
column where the force comparison is available. A further extraction
is used only to rule out divergence of the pressure caps. -/
theorem Family.contact (F : Family ν S p)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (T : Secant ν S p δ) (hT : T.Budget)
    (hsector : Sector M U B) (hb : Aperture b B)
    (hu : ∀ k, Measurable (Function.uncurry (U (b k))))
    (hv : Variation (M ∘ b) G W) (hd : Diagonal (M ∘ b) C)
    (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (spacing (t i))) atTop (𝓝 P))
    (hr : Radial G t (fun s => δ (Orbit.timeAct p s P))) (e : Expense W t)
    (hloop : ∀ u > 0, ∀ n, ∃ q : F.Truncation t u n,
      Nonempty (Loop (q.pressure hν hS hp ht hl) A (U ∘ b) b t (speed (Orbit.timeAct p) δ P))) :
    Contact (F.experiment hν hS hp) A (U ∘ b) t P (speed (Orbit.timeAct p) δ P) := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hP : P ∈ clusterLaws ν S p := ⟨_, ha, hl⟩
  have hi := T.interval hν hS hp hT hP
  have hf (u v : ℝ) : IntervalIntegrable (fun s => δ (Orbit.timeAct p s P)) volume u v := by
    have hi' := (hi u v).const_mul Real.pi⁻¹
    simpa only [speed, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using hi'
  obtain ⟨σ, c, hσ, hm, _⟩ := hv.extract e hf hr (hsector.samples hb)
    (hd.mono fun _ hk => ht.eventually hk)
  have htrace := T.trace hν hS hp hT hP (c := c) (ht.comp hσ.tendsto_atTop) hd hm
  have hx := hsector.endpoint hb.small hb.small hm
  refine Agreement.contact ?_ hb.small hσ.tendsto_atTop hu htrace hx
  refine agreement_of_loop hi fun u hpos n => ?_
  obtain ⟨q, hq⟩ := hloop u hpos n
  exact ⟨q.pressure hν hS hp ht hl, hq⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
