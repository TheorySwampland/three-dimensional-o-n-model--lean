module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Measure.Probe

/-! Rounded sites converge in width coordinates and stay in a common box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage)
open Dose.Leg (Geometry Magnetic)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ e h d γ : ℝ}


open Uniqueness.Rank.Radial.Angular
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass_nonneg)
open NonGaussian.Bridge.Arm (readCharge)
open Infrared.Moving (pairer pairer_apply)
open Infrared.Moving.Copy (center_eq sign_test)
open Dose.Neutral.Dipole (vacuum emptyWord)

variable (m : Scale S Q Δ) (r : Bond.Radial Q Δ μ) (hd : RadialData r e)
    {n : ℕ} {l : ℕ → Observable → ℝ} {x : Magnetic r.K Δ}
    {a b : ℕ → Site} {N : ℕ → ℝ}

theorem site_limit (z : Config 2 n) :
    Tendsto (fun i => m.atSite i ∘ m.sites i z) atTop (𝓝 z) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
  have hp := Stress.Shear.Net.Quadrature.position_tendsto m.realized.fine (z j)
  have ht := (tendsto_pi_nhds.mp hp k).div m.width one_ne_zero
  rw [div_one] at ht
  refine ht.congr fun i => ?_
  have ha : 0 < (m.a i).val := (m.a i).property
  have hu : 0 < (m.u i:ℝ) := Nat.cast_pos.mpr (m.pos i)
  simp only [Function.comp_apply,Pi.div_apply,position,atSite,reciprocal,sites]
  field_simp

theorem site_box : ∀ᶠ i in atTop, ∀ z : Point 2, radius z < 1 →
    tile (m.a i) z ∈ box (2*m.u i) := by
  have ha : Tendsto (fun i => (m.a i).val) atTop (𝓝 0) := m.realized.fine
  filter_upwards [ha.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    m.width.eventually_const_le (by norm_num : (3:ℝ)/4 < 1)] with i hi hs z hz
  apply mem_box_norm.mpr
  rw [← mul_le_mul_iff_of_pos_left (m.a i).property,← norm_sample_site]
  have hh := (norm_le_norm_sub_add (position (m.a i) (tile (m.a i) z)) z).trans
    (add_le_add (Stress.Shear.Net.Quadrature.distance (m.a i) z) (Collision.norm_le_radius z))
  change ‖position (m.a i) (tile (m.a i) z)‖ ≤ (m.a i).val * ((2*m.u i:ℕ):ℝ)
  change ‖position (m.a i) (tile (m.a i) z)‖ ≤ (m.a i).val + radius z at hh
  push_cast
  linarith only [hh,hi,hs,hz]

theorem mode_mean (i : ℕ) (q : Fin n → Bool) (z : Config 2 n) :
    (m.data r a b N).mean i (((m.data r a b N).probe i).mode q z) =
      (∏ j, Buffer.mass Δ (z j)) * (m.unit r i^n *
        readCharge (m.law i) (Heat.Sign.charge q (m.sites i z))) := by
  rw [data_mode,map_smul,smul_eq_mul,mul_assoc]
  change _ * (_ * Lattice.scalar _ _) = _
  rw [Lattice.scalar_apply,Lattice.mean_test]
  rfl

theorem mode_read (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i)))
    (i : ℕ) (q : Fin n → Bool) (z : Config 2 n) :
    (m.data r a b N).read i (((m.data r a b N).probe i).mode q z) =
      (∏ j, Buffer.mass Δ (z j)) * (m.unit r i^n * response (m.law i) (a i) (b i) (N i)
        (Heat.cosine (Heat.Sign.charge q (m.sites i z)))) := by
  rw [data_mode,map_smul,smul_eq_mul,mul_assoc,data_read _ _ hp,observable_test]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
