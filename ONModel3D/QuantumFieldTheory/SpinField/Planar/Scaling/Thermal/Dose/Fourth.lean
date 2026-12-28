module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Detector.Prediction

/-! Critical four-cluster tests exclude every nonmagnetic charge
from the first singlet band. All of the tests precede the heating
of the field. The physical space may depend on the realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Length.Remote (Peaks)
open Mirror (Packet Image Gap singlet)
open scoped Topology

/-- On the common physical plane, simplicity concerns the magnetic
sector alone. A nontrivial charge of energy strictly below three
is tested on a further realization of the same magnetic law. -/
def Physical (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (f : RealTest) : Prop :=
  ∀ (n : ℕ → ℕ) (hp : ∀ i, 0 < n i) (Q : FieldLaw 2) (Δ e : ℝ), StrictMono n →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (n i) (hp i))) Q →
    Bond.Detected Q Δ e →
    ∀ r X Y, Packet ν (e+1) n r X → Packet ν (e+1) n r Y →
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ I : Image ν (n ∘ v) (X ∘ v) (Y ∘ v),
      Module.finrank ℝ (singlet I.P I.vacuum e) ≤ 1 ∧
      ∀ χ, I.P.bottom χ < 3 → Sources (n ∘ v) (I.P.bottom χ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {hS : IsRawField S} {K M : ℝ} {L : ℕ}

theorem Physical.reads (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist) :
    Mirror.Reads ν S f (Set.Ioo 1 (11/4)) 1 0 := by
  intro n hp Q e hn hQ he hs r X Y hx hy
  obtain ⟨Δ,e',hd,_,_,_,hm,hs',_⟩ := hr.joint hν hf hn hQ
  have he' : e = e' := neg_injective ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective
    (tendsto_nhds_unique (hs 2 zero_lt_two) (hs' 2 zero_lt_two)))
  subst e'
  obtain ⟨v,hv,I,hi,hc⟩ := h n hp Q Δ e hn hQ hd r X Y hx hy
  refine ⟨v,hv,I,?_⟩
  rw [add_zero]
  refine ⟨fun χ => ?_,hi⟩
  by_contra! hlow
  have hχ : I.P.bottom χ < 3 := hlow.trans_lt (he.2.trans (by norm_num))
  have hr' := (hc χ hχ).exponent (hp := fun i => hp (v i)) ht hν hS hf (hn.comp hv)
    (hQ.1.comp hv.tendsto_atTop) hd
  linarith only [hlow,hr',(lt_min_iff.mp hm).1]

theorem Physical.flow (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist)
    (hp : Peaks K M L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C :=
  Budget.flow hν hS hf (hr.onClusters hν hf) (fun _ he => he.2)
    ht (h.reads hν hf hr ht) hp hK hM hL

theorem Physical.actual (h : Physical ν S f)
    (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hr : Bond.Recovers ν hS f) (ht : Current.BoundedTwist)
    (hp : Peaks K M L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L)
    {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2} (hq : 0 ≤ q)
    (hrow : HeatedLimit ν S f (Unit.T ν) q u Q P) :
    IsNondegenerate P ∧ P.toMeasure ≠ Measure.dirac (0 : Field 2) ∧
      (∀ r > (0 : ℝ), 0 < Reheat.profile P r ∧
        Tendsto (fun i => Reheat.value ν S f (Unit.T ν) q (u i) (hrow.pos i) r)
          atTop (𝓝 (Reheat.profile P r))) ∧
      ∃ D : ℝ, ∀ᶠ i in atTop, ∀ t ∈ Set.Icc 0 q, rate betaChi (Unit.T ν) m (u i) t < D := by
  obtain ⟨k,C,hC,hflow⟩ := h.flow hν hf hr ht hp hK hM hL
  obtain ⟨Δ,_,hd,_,hu,_⟩ := hr.joint hν hf hrow.strict hrow.critical
  have hQ : Q ∈ clusterLaws ν S f :=
    ⟨_,vanishing_reciprocal hrow.strict hrow.pos,hrow.critical.1⟩
  obtain ⟨V,hV,hv⟩ := Stress.Fixed.Construction.WallGate.cost_inner ht
  exact Induction.actual hν hS hf (hr.onClusters hν hf) (fun _ he => he.2)
    hV (eventually_atTop.mpr ⟨2,hv⟩)
    (.of_forall fun j => hr.local_prediction hν hf ht hC hflow j 12 (by decide))
    hq hrow (hr.scales hν hf hQ hd) (by linarith only [hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Fourth
end
