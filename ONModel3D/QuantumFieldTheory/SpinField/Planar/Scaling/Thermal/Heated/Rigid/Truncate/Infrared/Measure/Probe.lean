module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Infrared.Limit.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Source

/-! Interior probes and the normalized two-copy reading at an exterior dipole. -/

@[expose] public section
noncomputable section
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

def probe (i : ℕ) : Lattice.Probe where
  site := tile (m.a i)
  measurable := measurable_translationSite (m.a i)
  unit z := m.unit r i * Buffer.mass Δ z
  nonneg _ := mul_nonneg (m.unit_pos r i).le (mass_nonneg ..)
  continuous _ hz := continuousAt_const.mul
    (continuous_radius.continuousAt.rpow_const (Or.inl (radius_pos hz).ne'))

def density (ν : Collision.State) (a b : Site) (N : ℝ) : Bond.Observable :=
  (N * readCharge ν (dipole a b))⁻¹ • Infrared.center ν (Heat.cosine (dipole a b))

def data (a b : ℕ → Site) (N : ℕ → ℝ) : Response.Data ℕ where
  probe := m.probe r
  mean := fun i => Lattice.scalar (m.law i)
  read := fun i => pairer (m.law i) (density (m.law i) (a i) (b i) (N i))
  pair := fun i => Infrared.Moving.Copy.pair (m.law i) (density (m.law i) (a i) (b i) (N i))

theorem data_split (i : ℕ) (A B : Lattice.Angle) :
    (m.data r a b N).pair i (Lattice.tensor A B) =
      (Real.sqrt 2)⁻¹ * ((m.data r a b N).mean i A * (m.data r a b N).read i B -
        (m.data r a b N).read i A * (m.data r a b N).mean i B) :=
  Infrared.Moving.Copy.split _ _ _ _

theorem observable_test (p : XY.Charge Site) :
    Response.observable (Lattice.test p) = Heat.cosine p := by
  ext σ
  rw [Response.observable,ContinuousMap.comp_apply,Lattice.test_apply]
  rfl

theorem data_sign (hN : ∀ i, 0 < N i)
    (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i))) (i : ℕ)
    (B : Lattice.DoubleAngle) (hB : Dose.Neutral.Replica.Square B) :
    (m.data r a b N).pair i B ≤ 0 := by
  change Infrared.Moving.Copy.pair _ (density _ _ _ _) _ ≤ _
  rw [density,map_smul,center_eq,_root_.smul_apply,smul_eq_mul,← observable_test]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mul_pos (hN i) (hp i)).le)
    (sign_test (m.rows i).pos.le _ hB)

theorem data_read (hp : ∀ i, 0 < readCharge (m.law i) (dipole (a i) (b i))) (i : ℕ)
    (A : Lattice.Angle) : (m.data r a b N).read i A =
      response (m.law i) (a i) (b i) (N i) (Response.observable A) := by
  let p := dipole (a i) (b i)
  let ν := m.law i
  let X := Response.observable A
  have hi := X.continuous.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  have hu := Infrared.integrable_mul ν (Heat.cosine p) X
  have hh : 0 < readCharge ν p := hp i
  change pairer ν (density ν (a i) (b i) (N i)) A = outer ν p X / N i
  rw [pairer_apply,Infrared.pairing,density]
  change (∫ σ, ((N i * readCharge ν p)⁻¹ *
      (Heat.cosine p σ - readCharge ν p)) * X σ ∂ν.toMeasure) = _
  simp only [mul_assoc,sub_mul]
  rw [integral_const_mul,integral_sub hu (hi.const_mul _),integral_const_mul,outer]
  simp only [mul_comm (Heat.cosine p _)]
  rw [mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

def sites (i : ℕ) (z : Config 2 n) := tile (m.a i) ∘ z

theorem data_mode (i : ℕ) (q : Fin n → Bool) (z : Config 2 n) :
    ((m.data r a b N).probe i).mode q z =
      ((∏ j, Buffer.mass Δ (z j)) * m.unit r i^n) • Lattice.test (Heat.Sign.charge q (m.sites i z)) := by
  change (m.probe r i).mode q z = _
  rw [Lattice.Probe.mode,Lattice.Probe.multiplier]
  simp only [probe,Finset.prod_mul_distrib,Fin.prod_const]
  rw [mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.IR.Scale
end
