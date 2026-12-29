module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Intrinsic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Physical

/-! The thermal input of the selection argument from three separate
statements on the measured magnetic laws: the critical transport of
heat predictions, the local tests at unit dose, and a recorded tensor
on every infrared cluster. The bond part and the consistency of the
heated words are consequences of the measured laws. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian Set
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- The local statements which remain at unit dose: finite elimination,
one inserted bond, its directional derivatives and the radial windows. -/
def Local (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) :
    Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ Δ d : ℝ, Bond.Detected Q Δ d → 1/2 < Δ → Δ < 3/4 → 2*Δ < d →
      d + 1/1000 < min (4*Δ) (11/4) → Ratio (Unit.T ν) u (3-d) →
      ∀ η : ℝ, Strict (profile P) η → Heated.Expansion P Δ ∧
        ∃ E : Heat.SingleBond, Heat.Insertion h E ∧
          (∀ N : ℕ, ∃ M, Heated.Direction.Tests E N M) ∧
          ∃ κ ∈ Ico (max Δ (3/4-η/2)) (3/4), Heated.Measured h E κ

/-- A traceless tensor with its exterior tests on every infrared
cluster of a heated limit with vanishing scaled mass. -/
def Tensors (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) :
    Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (_h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    IsNondegenerate P → ∀ η C : ℝ, 0 < η → η ≤ 1/4 → 1 ≤ C →
    Length.Return.Powers 1 η C → Orbit P (profile P) η →
    Infrared.cluster P (profile P) ⊆ family S →
    ∃ D : ℝ, ∃ L : Axis.Scalar.TensorFamily (Infrared.cluster P (profile P)) D,
      Axis.Scalar.Recorded L

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Equator.Rigid.Measured ν S p)
    (hf : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C)

include hν hS hp hw hf

theorem Local.charged (hl : Local ν S p) : Charged ν S p := by
  obtain ⟨k,C,hC,hflow⟩ := hf
  have ha := Dose.Recovery.annularSource hν hS hp hw
  have hb := ha.recovers hν
  have hs := hb.onClusters hν hp
  obtain ⟨_,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hA := Dose.oneArm_of_cost hν hV (eventually_atTop.mpr ⟨2,hv⟩)
  have hF : ∀ᶠ N in atTop, Dose.Forest ν (Unit.T ν) N := by
    refine Eventually.of_forall fun N => ?_
    obtain ⟨_,hk,_,hH,hl'⟩ :=
      hb.local_prediction hν hp Current.bounded_twist hC hflow N 12 (by decide)
    exact Dose.Prediction.forest hν hS hp hs (fun _ he => he.2) hV
      (eventually_atTop.mpr ⟨2,hv⟩) (Dose.Induction.twelve hν hS hp hs (fun _ he => he.2)
        hV (eventually_atTop.mpr ⟨2,hv⟩) hk hH hl')
  intro u Q P h hz Δ d hd h₁ h₂ h₃ h₄ hr η hy
  exact ⟨(Heated.Exterior.fixedOrder hν hp ha hC hflow).ratios hν hS hp hb hA hF zero_lt_one h,
    hl u Q P h hz Δ d hd h₁ h₂ h₃ h₄ hr η hy⟩

theorem Local.tests (hl : Local ν S p) (hb : Bond.Recovers ν hS p) : LocalTests hν hS hp hb :=
  ((hl.charged hν hS hp hw hf).actual hν hS hp hb hf).localTests hν hS hp hb

theorem input_of_end (he : Kelvin.End ν S p hS) (hl : Local ν S p) :
    Uniqueness.ThermalInput ν S p hS := by
  have hb : Bond.Recovers ν hS p :=
    Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.recovers hν hS hp hw
  exact ⟨hb,Input.of_kelvin hν hS hp hb hf he (hl.tests hν hS hp hw hf hb)⟩

theorem input_of_tensors (hd : Tensors ν S p) (hl : Local ν S p) :
    Uniqueness.ThermalInput ν S p hS := by
  have hb : Bond.Recovers ν hS p :=
    Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.recovers hν hS hp hw
  exact input_of_end hν hS hp hw hf
    (Kelvin.End.of_germs hν hS hp hb (hl.tests hν hS hp hw hf hb) hd) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
