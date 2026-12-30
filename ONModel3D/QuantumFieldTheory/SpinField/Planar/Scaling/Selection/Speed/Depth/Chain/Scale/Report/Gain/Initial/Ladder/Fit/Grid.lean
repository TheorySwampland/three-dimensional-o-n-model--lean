module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit

/-! Reserve both reconstruction estimates on the same
finite grid. The fine grid additionally supports the symmetric
terminal experiment. The second grid may be refined later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory NonGaussian Critical StatisticalMechanics
open Recovery.Letter
open Piece (Row Heights Index)
open Quantize (Plan)
open Restart.Symmetry (shifted Adapted Group3 plan)
open Ladder.Cross (Layout Ready accuracy)
open Degrade (Alphabet)
open Carrier.Common (HarmonicStart)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r N : ℕ}
    {ε δ d m b : ℝ} {X : Layout ν δ q r m} {e : Tag.Gain}

theorem refined (hν : IsFreeBoundaryState betaChi ν) (X : Layout ν δ q r m) (u : Tag.Gain)
    (hb : 0 < b) :
    ∃ (S : Finset unitInterval) (P : Plan ↥S (volume : Measure unitInterval)),
      Ready X (P.power (Index q)) ∧ Degrade.Accurate (P.power (Index q)) r m u.val ∧
      Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ ≤ b := by
  obtain ⟨a,g,ha,hg,h⟩ := X.ready hν
  obtain ⟨c,t,hc,ht,h'⟩ := Degrade.accurate q r m u.pos
  obtain ⟨S,P,hP,hb'⟩ := plan q r (ha.trans_le (le_max_left _ c)) (lt_min hg ht) hb
  exact ⟨S,P,h (accuracy hP (le_max_left _ _) (min_le_left _ _)),
    h' (accuracy hP (le_max_right _ _) (min_le_right _ _)),hb'⟩

set_option synthInstance.maxSize 512 in
theorem fitted (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ ε)
    (hg : Guard ε d) (hb : 0 < b) (hp : Precision X N e d b) (u : Tag.Gain) :
    ∃ (S : Finset unitInterval) (P : Plan ↥S (volume : Measure unitInterval))
      (f : Row q r → RealTest) (R : Piece.Vector q r → Law (Alphabet (P.power (Index q)) r))
      (ρ : Group3 →* Equiv.Perm (Alphabet (P.power (Index q)) r)),
      Ready X (P.power (Index q)) ∧ Degrade.Accurate (P.power (Index q)) r m u.val ∧
      Tag.Fits ν ε f R e b ∧ Adapted f R ρ ∧ HarmonicStart R ∧
      Samples ν (P.power (Index q)) m b f R := by
  have hq := X.D.test.height
  have hr := X.D.fine.positive
  obtain ⟨b',hb',h⟩ := smooth hν hq hr X.D.test.positive hb
  obtain ⟨S,P,hu,hv,hw⟩ := refined hν X u hb'
  obtain ⟨f,n,s,hs,hf,ht,hy⟩ := h P hw
  let U := shifted P q r m
  let R := Harmonic.rule U n s
  refine ⟨S,P,f,R,Restart.Symmetry.report P q r,hu,hv,?_,ht,⟨U,n,s,hs,rfl⟩,hy⟩
  exact ⟨hq,hr,hf,Harmonic.stable U n hs,Harmonic.continuous U n s,
    Harmonic.analytic U n s,fun _ ht' => Harmonic.tagged_bounds U n e hs ht',hb,
    terminal hu hδ hg hp.margin hy (Harmonic.continuous U n s)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
