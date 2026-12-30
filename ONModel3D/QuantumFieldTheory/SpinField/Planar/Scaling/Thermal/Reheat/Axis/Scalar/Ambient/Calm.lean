module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Demand a calm thermal grid only for the endpoints of the corresponding heated orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Scalar Axis.Scalar.Root.Gaussian Axis.Scalar.Ambient
open UniqueCFT.Modular.Inclusion (Ground)
open Infrared (cluster)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ}

open Axis.Surface.Contact (Calm)

def PhysicalSurface (S : LatticeFamily) (Q : FieldLaw 2) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (N : Ground E),
      Extension N ∧ MagneticPulses Q N ∧
      ∀ {K : Set (FieldLaw 2)} {H : ℝ} (d : Design), 0 ≤ H → d.Settled S K H 0 1 →
        d.Screened → Q ∈ K → ∀ {F : Entries}, F = d.limitTensor S Q →
        Plate.Euclidean Q F → ∀ (B : Reflection Q) (D : ℝ), 0 < D →
        Plate.Estimate B F D → ∀ h : Bounds B F (192*D), Axis.Scalar.Ambient.Reading h

def CalmSurface (S : LatticeFamily) : Prop :=
  ∀ {η c C : ℝ}, Growth η c C → 0 < η → 0 < c → 0 < C →
  ∀ {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {t : ℕ → ℝ},
    Realization S b a z Q → Tendsto t atTop atTop → (∀ n, (a n).val = (Real.exp (t n))⁻¹) →
    Calm b t → PhysicalSurface S Q

def CalmLimit (S : LatticeFamily) (Y : FieldLaw 2) : Prop :=
  ∃ (b : ℕ → Length.Band) (a z : ℕ → Spacing) (t : ℕ → ℝ),
    Realization S b a z Y ∧ Tendsto t atTop atTop ∧
    (∀ n, (a n).val = (Real.exp (t n))⁻¹) ∧ Calm b t

theorem axis_of_calm (ht : Current.BoundedTwist) (hS : IsRawField S) (hs : CalmSurface S)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C) (ho : Orbit P G η)
    (hr : ∀ Y ∈ cluster P G, CalmLimit S Y) :
    ∀ Q ∈ cluster P G, Scales Q (axisDimension Q) ∧ Conformal (componentKernel Q) (axisDimension Q) := by
  have hsub : cluster P G ⊆ family S := by
    intro Y hY
    obtain ⟨b,a,z,_,h,_⟩ := hr Y hY
    exact ⟨b,a,z,h⟩
  let B := fun Q (hQ : Q ∈ cluster P G) => Classical.choice (Reflection.of_family hS (hsub hQ))
  obtain ⟨d,H,D,m,hH,hd,hsc,_,hm,he⟩ := Design.plates ht hS hg hc hC ho hsub B
  refine fun _ hQ => Axis.Scalar.Ambient.endpoint m hS hg hc hC ho hsub he ?_ hQ
  intro R hR
  obtain ⟨b,a,z,t,h,ht,he',hcalm⟩ := hr R hR
  obtain ⟨E,_,_,_,N,hext,hp,hread⟩ := hs hg ho.strict.gap hc hC h ht he' hcalm
  refine ⟨E,_,_,_,N,hext,hp,fun _ => ?_⟩
  have ht' := congrArg (fun x : ∀ Q, Q ∈ cluster P G → Entries => x R hR) hm
  exact hread d hH hd hsc hR ht' (he R hR) (m.chart R hR) D m.positive
    (m.estimate hS hg hc hC ho hsub R hR) (m.bounds hS hg hc hC ho hsub R hR)

/-- Only the endpoint laws of the heated orbit need a calm realization. -/
def CalmEnds (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest) : Prop :=
  ∀ {u : ℕ → ℕ} {Q P : FieldLaw 2} (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P),
    Tendsto (Unit.T ν) atTop atTop →
    Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0) →
    AxisLimit ν S p (Unit.T ν) 1 u h.pos (profile P) →
    ∀ {η c C : ℝ}, Growth η c C → 0 < c → Orbit P (profile P) η →
      ∀ Y ∈ cluster P (profile P), CalmLimit S Y

open Heated.Rigid

theorem input_of_calm {hS : IsRawField S} (b : Heated.Insertion.Base ν S hS p)
    (hs : CalmSurface S) (he : EndpointEstimate ν S p) (hr : CalmEnds ν S p) :
    Uniqueness.ThermalInput ν S p hS := by
  have ht := Current.bounded_twist
  have hf := Eventually.of_forall (f := atTop) (forests b)
  obtain ⟨l,hl,J,M,hJ,hM,hw⟩ := Length.Remote.peaks ht
  obtain ⟨hi,hm,hn,η,C,hη,hη',hC,hg⟩ :=
    Length.data_of_prefix ht (hw.ends (by omega)) hJ.le hM (hw.sources 1) hl
  have hC' := zero_lt_one.trans_le hC
  have hc := inv_pos.mpr hC'
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hx : Unit.OnClusters ν S p (Set.Iio (11/4)) := by
    intro u hu Q hu' hl
    obtain ⟨d,hd,hs⟩ := b.recovers.onClusters b.free b.nonzero u hu Q hu' hl
    exact ⟨d,hd.2,hs⟩
  refine ⟨b.recovers,ht,hf,hi,hm,hn,?_⟩
  intro u Q P h hz _ _ _
  obtain ⟨_,ho⟩ := actual b.free hS b.nonzero hx ht hf zero_le_one h hz hg.growth hη hc hC'
  have hl := axis_limit b.free hS b.nonzero h hT zero_le_one
  have hend := axis_of_calm ht hS hs hg.growth hc hC' ho (hr h hT hz hl hg.growth hc ho)
  exact (he u Q P h hz η ho _ _ hg.growth hc hC' hend
    (large_of_endpoint b.free hS b.nonzero h hT hz ho hg.growth hc hC' hend)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
