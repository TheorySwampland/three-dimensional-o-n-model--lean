module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Series

/-! The physical implication needs the two raw velocity laws,
the actual finite detector and the long-period real returns.
The period tests and normalization are consequences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Filter MeasureTheory Module Reference Letter Selection.Residue
open Letter.Packet.Field
open Period (StationaryCoordinates Neutral)
open Period.Magnetic (insertion period_extension realRow)
open Period.Separated (along speed)
open UniqueCFT.Rigidity.Arc (scalar complexSeries QuotientRing RealJet)
open Selection.Path Network
open Network.Flow (Wide Frame Tuning Response)
open Network.Flow.Joint (cost_nonneg measurable_cost base right field)
open Radial.Magnetic.Word
open scoped Topology Matrix

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Neutral s) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {s₀ ℓ β : ℝ}
    {κ κ' ι ι' : Type}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype κ'] [MeasurableSpace κ'] [DiscreteMeasurableSpace κ'] [Nonempty κ']
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [Fintype ι'] [MeasurableSpace ι'] [DiscreteMeasurableSpace ι']
    {F : Frame κ} {G : Frame κ'} {T : Tuning κ} {M : Tuning κ'}
    {o : F.Tables} {j : G.Tables} {V W : Flow.Family → ℝ}
    (B : F.Solvable ι T r o V) (L : G.Solvable ι' M r j W) (data : L.PeriodData)
    {u b : Wide} {ρ K γ δ η : ℝ}
    {d : ℕ → Modes v} {z₀ : ℕ → Table.Map G.Tone}
    {X Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {l : ℕ}
    {C : Flow.Joint.Space F G → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

open Period.Magnetic.Print (scaled)
open Flow.Joint.Arc (Match)

set_option maxHeartbeats 1600000 in
theorem of_match (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (he : Low.Outer v)
    (hG : ∀ n, ∃ H : Matrix (Fin r) (Fin r) (Period.Separated.Quotient a.drift n),
      Hᵀ = H ∧ H * a.measured n w.increment = (a.measured n w.increment)ᵀ * H ∧
      H.map (Period.Separated.residue a.experiment.zero) = 1)
    (hu : 0 < u.val) (hs : u.val ≤ 1/10) (hb : b.val = u.val*(1/2))
    (hbu : b.val < u.val) (hg : u.val < γ) (hδ : 0 < δ) (ht : γ+2*δ ≤ 1)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled G Y v.val i) = G.slice j v.width i)
    (hc : C (base F G o j u.val) = 1)
    (hC : AnalyticAt ℝ C (base F G o j u.val))
    (ha : Match B L a.experiment.zero a.inverse (fun n => a.measured n w.increment) X Y u l C)
    (hD : ∃ g, AnalyticAt ℝ g (F.slice o u.width) ∧ Flow.Joint.Arc.Reads a.drift o X u g)
    (hk : Flow.Joint.Detect.Covers (scaled F X b.val) (scaled G Y b.val))
    (hd : ∃ x : ℕ → Modes v, Tendsto x atTop (𝓝 0) ∧ x =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (h₀ : Identify.Reads hν G u.val (mesh s₀ ℓ) z₀)
    (hr : ∀ Z : ((Fin r → ℝ)) → Table.Map G.Tone, AnalyticAt ℝ Z 0 → Z 0 = G.slice j b.width →
      (∀ i, complexSeries (Fin r) (scaled G Y b.val i) - scalar (fun x => Z x i) ∈
        forceIdeal (fun k => complexSeries (Fin r) (a.drift k))) →
      ∃ z ρ, Returns s a data u γ (G.widen b.val u.val ∘ Z ∘ s.orthonormalBasis.toBasis.equivFunL)
        ν S p H β s₀ ℓ z₀ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  obtain ⟨g,hg₀,hr₀⟩ := hD
  obtain ⟨ρ,K,R,_,hR⟩ := Flow.Joint.exists_response B L u C hC
  have h₁ : (0:ℝ) < 1/2 := one_half_pos
  have h₂ : (1/2:ℝ) ≤ 1 := (half_lt_self one_pos).le
  obtain ⟨J,hJ,hP,hj,q,hL,hA⟩ :=
    ha.evaluate R hu h₁ h₂ hs hb hbu a.experiment.flat hX hY hC hR hg₀ hr₀
      a.marker (a.marker_normal 1) (fun _ _ => Flow.Joint.Arc.marker_speed a)
  have hn := Flow.Joint.increment_analytic G j B l hbu.le
  rw [hb] at hn
  exact of_pair s a w B L data R hu (Pi.basisFun ℝ (Fin r)) h₁ h₂ hP hj q
    hν hS hp hw hQ hℓ hβ hH hv he hn hG hA hR hc hb hbu hg hδ ht
    hJ hk hL hd h₀ hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
