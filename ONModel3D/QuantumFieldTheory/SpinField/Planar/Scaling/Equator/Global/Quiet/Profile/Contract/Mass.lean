module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Boundary.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import Mathlib.Tactic.Ring

/-! The mesh volume is counted once. At any fixed spacing the
infinite sum for a compact test agrees with every large enough
finite box, even when the test depends on the spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract

open Critical MeasureTheory Filter StatisticalMechanics
open Stress.Fixed.Construction.Response (mesh mesh_vanishing)
open QFTInfra.Foundation (Point)
open scoped Topology

def mass (t : ℝ) (f : RealTest) :=
  ∑' i : Site, (mesh (width t)).val^3 *
    f (OrderedPhase.samplePoint (inverseMesh (mesh (width t))) i)

variable {f g w : RealTest} {t : ℕ → ℝ}

theorem mass_box (t : ℝ) (hf : HasCompactSupport ⇑f) :
    ∀ᶠ Λ : Finset Site in atTop, mass t f =
      ∑ i ∈ Λ, (mesh (width t)).val^3 * f (OrderedPhase.samplePoint (inverseMesh (mesh (width t))) i) := by
  obtain ⟨R,hR⟩ := OrderedPhase.exists_sample_box (inverseMesh (mesh (width t))) f hf
  filter_upwards [eventually_ge_atTop (box R)] with Λ hΛ
  exact tsum_eq_sum fun i hi => by rw [hR i (fun h => hi (hΛ h)),mul_zero]

theorem mass_close (t : ℝ) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g)
    (hw : HasCompactSupport ⇑w) {η : ℝ} (h : ∀ x, |f x - g x| ≤ η * w x) :
    |mass t f - mass t g| ≤ η * mass t w := by
  obtain ⟨Λ,h₁,h₂,h₃⟩ := ((mass_box t hf).and ((mass_box t hg).and (mass_box t hw))).exists
  rw [h₁,h₂,h₃,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hp := (pow_pos (mesh (width t)).property 3).le
  rw [← mul_sub,abs_mul,abs_of_nonneg hp,mul_left_comm η]
  exact mul_le_mul_of_nonneg_left (h _) hp

theorem integral_mass (ht : Tendsto t atTop atTop) (hf : HasCompactSupport ⇑f) :
    Tendsto (fun i => mass (t i) f) atTop (𝓝 (∫ x, f x)) := by
  have hv : Vanishing (fun i => mesh (width (t i))) := mesh_vanishing.comp (width_grows ht)
  refine (Recovery.Block.Union.Boundary.Integral.riemann hv f.continuous hf).congr' ?_
  exact .of_forall fun i => by
    simp only [mass,samplePoint_inverseMesh]
    rfl

theorem changing_mass (ht : Tendsto t atTop atTop) {F : ℕ → RealTest}
    (hF : ∀ i, HasCompactSupport ⇑(F i)) (hf : HasCompactSupport ⇑f)
    (hw : HasCompactSupport ⇑w) {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (h : ∀ i x, |F i x - f x| ≤ η i * w x) :
    Tendsto (fun i => mass (t i) (F i)) atTop (𝓝 (∫ x, f x)) := by
  have h₀ := hη.mul (integral_mass ht hw)
  rw [zero_mul] at h₀
  refine (integral_mass ht hf).congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀ (fun _ => dist_nonneg) ?_
  intro i
  change dist (mass (t i) f) (mass (t i) (F i)) ≤ η i * mass (t i) w
  rw [Real.dist_eq,abs_sub_comm]
  exact mass_close (t i) (hF i) hf hw (h i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Contract
end
