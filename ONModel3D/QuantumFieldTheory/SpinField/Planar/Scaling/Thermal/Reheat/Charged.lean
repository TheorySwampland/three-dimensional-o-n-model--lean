module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Local unscaled charge comparisons for both uses of magnetic
identification. Consistency at any positive dose and dilation on
an exact-power orbit are conclusions of the two experiments. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian Set
open Equator.Rigid (SmoothWindow)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {e q : FieldLaw 2 → ℝ → ℝ} {Z A : FieldLaw 2 → ℝ} {B K H E : ℝ} {w : ℝ → ℝ}

def Axis.Charges (S : LatticeFamily) (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) : Prop :=
  ∀ P ∈ family S, Quiet q Z P → ∀ Δ : ℝ, 1/2 < Δ → Δ < 3/4 →
    (∀ t > (0:ℝ), profile P t = t ^ (-2*Δ)) → Sparse.Samples S P

theorem Axis.Charges.kernels (h : Axis.Charges S q Z) (hS : IsRawField S) : Axis.Kernels S q Z := by
  obtain ⟨_,hη,_,hc,_,hC,hg⟩ := Length.Remote.growth Current.bounded_twist
  intro P hP hh Δ hlo hhi hp
  have hs := h P hP hh Δ hlo hhi hp
  apply Axis.Higher.of_all
  rintro _ _ ⟨n,rfl⟩ l x hx r
  rw [hs.entry hS hg hη hc hC hP r.property l hx,hp r.val r.property,
    ← Real.rpow_mul_natCast r.property.le,Nat.cast_add]
  congr 2
  ring

def Charged (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) :
    Prop :=
  ∀ (u : ℕ → ℕ) (Q P : FieldLaw 2) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    ∀ Δ d : ℝ, Bond.Detected Q Δ d → 1/2 < Δ → Δ < 3/4 → 2*Δ < d →
      d + 1/1000 < min (4*Δ) (11/4) → Ratio (Unit.T ν) u (3-d) →
      ∀ η : ℝ, Strict (profile P) η →
        Heated.Calibration.Ratios h ∧ Heated.Expansion P Δ ∧
        ∃ E : Heat.SingleBond, Heat.Insertion h E ∧
          (∀ N : ℕ, ∃ M, Heated.Direction.Tests E N M) ∧
          ∃ κ ∈ Ico (max Δ (3/4-η/2)) (3/4), Heated.Measured h E κ

theorem Charged.actual (h : Charged ν S p) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (hf : ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Dose.Transport.Flow ν k C) : Actual ν S p := by
  obtain ⟨_,_,hC,hflow⟩ := hf
  have hs := hr.onClusters hν hp
  obtain ⟨_,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hA := Dose.oneArm_of_cost hν hV (eventually_atTop.mpr ⟨2,hv⟩)
  have hF : ∀ᶠ N in atTop, Dose.Forest ν (Unit.T ν) N := by
    refine Eventually.of_forall fun N => ?_
    obtain ⟨_,hk,_,hH,hl⟩ := hr.local_prediction hν hp Current.bounded_twist hC hflow N 12 (by decide)
    exact Dose.Prediction.forest hν hS hp hs (fun _ he => he.2) hV
      (eventually_atTop.mpr ⟨2,hv⟩) (Dose.Induction.twelve hν hS hp hs (fun _ he => he.2)
        hV (eventually_atTop.mpr ⟨2,hv⟩) hk hH hl)
  intro u Q P hu hz Δ d hd hlo hhi hl he hratio η hy
  obtain ⟨hm,ht⟩ := h u Q P hu hz Δ d hd hlo hhi hl he hratio η hy
  exact ⟨hm.consistent hν hS hp hg hr hA hF zero_lt_one hu hy,ht⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hcrit : Equator.Rigid.Measured ν S p)
    (htrial : ∀ Q ∈ clusterLaws ν S p, ∃ u, ∃ h : Realizes ν S p u Q, Bond.Stationary.Trial h hS)
    (hdose : Dose.Recovery.Plane ν S p (fun e d => d ≤ e))
    (hplane : Plane S e Z B K H E) (hw : SmoothWindow w) (hs : Axis.Strip S w (quotient e) Z)
    (hk : Axis.Charges S (quotient e) Z) (ht : Axis.TraceTests S (quotient e) Z A)
    (hang : AngularTests S (secant (quotient e) Z))
    (he : Probe.End ν S p hS) (hl : Charged ν S p)

include hν hp hcrit htrial hdose hplane hw hs hk ht hang he hl

theorem Input.of_charged : Input ν S p hS := by
  obtain ⟨hr,hf⟩ := Dose.Recovery.critical hν hp hcrit htrial hdose
  exact of_lattice hν hS hp hcrit htrial hdose hplane hw hs (hk.kernels hS)
    ht hang he (hl.actual hν hS hp hr hf)

theorem positive_of_charged : Positive betaChi (Unit.T ν) m := by
  obtain ⟨hr,hf⟩ := Dose.Recovery.critical hν hp hcrit htrial hdose
  exact positive_of_lattice hν hS hp hcrit htrial hdose hplane hw hs (hk.kernels hS)
    ht hang he (hl.actual hν hS hp hr hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
