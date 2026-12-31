module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Coupling
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Pair

/-! The same positive number is read on every refining ultrafilter
of one primary sequence. This gives convergence of the normalized
covariance on that whole sequence. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far

open Filter Synchronous Projection
open QuantumFieldTheory.SpinField Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Thermal.Bond (width strong_pair)
open Thermal.Bond.Single.Barrier.Compact (from_strong)
open Thermal.Bond.Single.Barrier.Compact.Variable (source)
open Thermal.Infrared.Correlation (outer)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {U : ℕ → Reading} {ρ : ℝ}

theorem pair_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (f : RealTest)
    {s : ℕ} (hs : 0 < s) {X : Reading} (hc : E ν X = 0) :
    ⟪source ν s X,Thermal.Bond.pair ν hS f outer (reciprocal s hs)⟫_ℝ =
      cov ν X (window ν hS f hs) / D ν X (width 1 s) := by
  rw [source,real_inner_smul_left,← D_eq_DX hν,← P_eq_predicted hν]
  change _ * ⟪P ν _ (vec ν X),vec ν (window ν hS f hs)⟫_ℝ = _
  rw [inner_exterior ν _ (exterior ν hS f hs),inner_vec,cov,hc,zero_mul,sub_zero,inv_mul_eq_div]

theorem overlap (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f u Q)
    (hρ : 0 < ρ) (hr : ρ < 3)
    (ha : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop →
      ∃ M > (0:ℝ), Compact.Input ν p u r U ρ M)
    (hs : ∀ᶠ i in atTop, Unit.Scalar (U i))
    (hc : ∀ᶠ i in atTop, E ν (U i) = 0)
    (hp : ∀ᶠ i in atTop, Positive (U i)) :
    ∃ b > (0:ℝ), Tendsto (fun i =>
      cov ν (U i) (window ν hS f (h.pos i)) / D ν (U i) (width 1 (u i))) atTop (𝓝 b) := by
  obtain ⟨P,_,_⟩ := Primary.angular hν hS hf hQ
  obtain ⟨b,hb,hb'⟩ := coupling hν hS hf hQ P.geometry (integrableWords_of_limit h.limit)
  refine ⟨b,hb,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro p htop
  obtain ⟨M,_,hm⟩ := ha p htop
  obtain ⟨_,v,hv,hv'⟩ := Line.anchor hν hS hf hQ h htop hρ hr hm
    (hs.filter_mono htop) (hc.filter_mono htop) (hp.filter_mono htop) P.geometry
  have ht := hv'.inner h.limit.1 htop (from_strong htop (strong_pair hS outer h.limit))
  rw [hb' hv] at ht
  exact ht.congr' ((hc.filter_mono htop).mono fun i hi => pair_eq hν hS f (h.pos i) hi)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far
