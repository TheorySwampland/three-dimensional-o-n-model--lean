module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Arithmetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient

/-! Place all physical observables on one stationary Taylor arc, using the projected jets of this same arc at adjacent orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Germ (specialize)
open Terminal (Arc readJet readJet_local)
open Selection.Valuation (reduction reduction_zero reduction_surjective dot_reduction)
open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {n m : ℕ}
    {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}

open Network.Flow.Grade (Realizes)
open Residue.Fixed (Represents)
open Residue (Expands)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
variable {c : ℝ → ι → ℝ} {v : FormalMultilinearSeries ℝ ℝ (ι → ℝ)}
    {a : Arc ι}

theorem stationary_read (ha : IsLocalHom a) (hz : ∀ i, a (complexSeries ι (Z i)) = 0)
    (n : ℕ) :
    ∃ ψ : QuotientRing ι Z n →ₐ[ℝ] RealJet n,
      ∀ {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}, Realizes Z p f →
        specialize ψ p = reduction n (a (UniqueCFT.Rigidity.Arc.scalar f)) := by
  let R := (readJet n).comp a
  have hl : IsLocalHom R := by
    have := readJet_local n
    exact ⟨fun p hp => isUnit_of_map_unit a p (isUnit_of_map_unit (readJet n) _ hp)⟩
  have hf (i) : R (complexSeries ι (Z i)) = 0 := by
    rw [show R (complexSeries ι (Z i)) = readJet n (a (complexSeries ι (Z i))) from rfl,
      hz,map_zero]
  refine ⟨QuotientRing.evaluate Z n R le_rfl hl hf,fun {p f} h => ?_⟩
  have he := h.2
  simp only [forceIdeal,Ideal.mem_iInf,RingHom.mem_ker] at he
  exact sub_eq_zero.mp ((map_sub R _ _).symm.trans (he n R hl hf))

theorem arc_coeff (hc : HasFPowerSeriesAt c v 0) (h₀ : c 0 = 0)
    (ha : IsLocalHom a) (hr : Represents a v) (hf : AnalyticAt ℝ f 0) (i : ℕ) :
    PowerSeries.coeff i (a (UniqueCFT.Rigidity.Arc.scalar f)) = ((coeff 0 (f ∘ c) i : ℝ) : ℂ) := by
  obtain ⟨p,hp⟩ := hf
  have hv : v 0 = 0 := by
    ext
    rw [hc.coeff_zero,h₀]
    rfl
  rw [Residue.Fixed.scalar_coeff ha hr hv hp]
  have hp' : HasFPowerSeriesAt f p (c 0) := by rwa [h₀]
  have ht := Residue.Restriction.expands_coeff (hp'.comp hc)
  have hu := Shield.Frontier.Letter.Activation.Record.Arc.expands (hp'.comp hc).analyticAt
  rw [ht.unique hu (.of_forall fun z => by simp only [zero_add])]

theorem along (hc : HasFPowerSeriesAt c v 0) (h₀ : c 0 = 0)
    (ha : IsLocalHom a) (hr : Represents a v) (hz : ∀ i, a (complexSeries ι (Z i)) = 0)
    (hZ : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0) (n : ℕ) :
    ∃ (φ : QuotientRing ι Z n →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing ι Z (n+1) →ₐ[ℝ] RealJet (n+1)),
      (∀ p, specialize φ p = Jet.project n (specialize ψ p)) ∧
      ∀ {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}, Realizes Z p f →
        top n (Jet.dot n (specialize ψ p)) = ((n+1:ℕ):ℝ) * coeff 0 (f ∘ c) (n+1) := by
  obtain ⟨ψ,hψ⟩ := stationary_read ha hz (n+1)
  obtain ⟨φ,hφ⟩ := Network.Flow.Joint.Arc.lower hZ le_rfl ψ
  refine ⟨φ,ψ,hφ,fun {p f} h => ?_⟩
  rw [hψ h,top_dot,arc_coeff hc h₀ ha hr h.1,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
