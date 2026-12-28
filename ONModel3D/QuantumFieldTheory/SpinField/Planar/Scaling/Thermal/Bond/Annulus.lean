module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Annulus.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return

/-! Recover the signed thermal insertion and its unit from scalar
tests. The same limiting random variable works for every realization
of the magnetic law, even for a nonmonotone sequence of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

/-- Source tests are scalar pairings on the magnetic law and three
resampled lattice correlations. No limiting heat vector is supplied. -/
def AnnularSource (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest) : Prop :=
  ∀ Q ∈ clusterLaws ν S f, ∃ (A : Annulus) (J : ℝ → ℝ) (Δ : ℝ) (μ : Spectrum),
    Nonempty (Radial Q Δ μ) ∧ A.Selects ν hS f Q J ∧ Annulus.Measures J μ

/-- The orientation is fixed on the entire set of realizing sequences. -/
def Intrinsic (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    {Q : FieldLaw 2} (L : Line Q) : Prop :=
  ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i), Tendsto u atTop atTop →
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
    Directed ν hS f hup L

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {L M : Line Q} {Δ e : ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}

theorem AnnularSource.recovers (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν) :
    Recovers ν hS f := by
  intro u hup Q hu hc
  obtain ⟨A,J,Δ,μ,d,hs,hm⟩ := h Q ⟨_,vanishing_reciprocal hu hup,hc.1⟩
  obtain ⟨hl,_⟩ := hs.directed hν hu.tendsto_atTop hc
  obtain ⟨v,hv,ht⟩ := hs.further u hup hu hc
  obtain ⟨hb,hv'⟩ := hs.profile.spectral hl hm
  exact ⟨v,_,Δ,μ,hv,d,hb,hv',ht.estimate hν (hu.comp hv).tendsto_atTop hs.profile hl⟩

theorem AnnularSource.intrinsic (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ (L : Line Q) (Δ e : ℝ), Detected Q Δ e ∧ L.Dimension e ∧
      Intrinsic ν hS f L ∧ ∀ hw : Collision.HasProducts Q, L.Anchor hw := by
  obtain ⟨A,J,Δ,μ,d,hs,hm⟩ := h Q hQ
  obtain ⟨hl,e,he⟩ := hs.dimension hν hf hQ
  obtain ⟨hb,hv⟩ := hs.profile.spectral hl hm
  refine ⟨hs.profile.line hl,Δ,e,⟨_,μ,d,he,hb,hv⟩,he,?_,
    fun hw => (hs.positive hw).anchor hs.profile hl⟩
  intro u hup hu hc
  obtain ⟨_,hh⟩ := hs.directed hν hu hc
  exact hh

theorem Intrinsic.unique (h : Intrinsic ν hS f L) (h' : Intrinsic ν hS f M)
    (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) {a : ℝ} (ha : 0 < a) :
    L.sphere a = M.sphere a :=
  (h u hup hu hc a ha).unique (h' u hup hu hc a ha) hc.1

/-- Both parts of the heat-unit limit, including the moving outer
projection, in the original lattice normalization. -/
theorem AnnularSource.joint (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ (L : Line Q) (Δ e : ℝ), Detected Q Δ e ∧ L.Dimension e ∧ Intrinsic ν hS f L ∧
      ∀ (u : ℕ → ℕ) (hup : ∀ i, 0 < u i), Tendsto u atTop atTop →
        HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q →
        Unit.Scale ν u e ∧ Ratio (Unit.T ν) u (3-e) ∧
        ∀ (a : ℝ) (v : ℕ → ℝ), 0 < a → Tendsto (fun i => v i / u i) atTop (𝓝 a) →
          Strong hS f hup (fun i => (Unit.p ν (u i))⁻¹ • P ν (v i) 0)
            (a ^ (-e) • L.sphere (4*a)) := by
  obtain ⟨L,Δ,e,hd,he,hi,_⟩ := h.intrinsic hν hf hQ
  refine ⟨L,Δ,e,hd,he,hi,fun u hup hu hc => ?_⟩
  have hh := hi u hup hu hc
  have hs := hh.realizes.scale hν hu hc.1 he ((h.recovers hν).calibration hν hf)
  exact ⟨hs,Unit.ratio hu hs,fun _ _ ha hv => hh.insertion hν hu hc.1 he ha hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
