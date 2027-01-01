module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Series

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Force

/-! The short table can also be extended. All entries and every
finite stationary quotient use this single real analytic lift. -/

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
open Network.Flow.Joint (cost_nonneg measurable_cost base left field)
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
    (B : F.Solvable ι T r o V) (L : G.Solvable ι' M r j W)
    {u b : Wide} {ρ K γ δ η : ℝ}
    {d : ℕ → Modes v} {z₀ : ℕ → Table.Map G.Tone}
    {X Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {l : ℕ}
    {C : Flow.Joint.Space F G → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}

open Period.Magnetic.Print (scaled)
open Flow.Joint.Arc (Match)

set_option maxHeartbeats 1600000 in
theorem left_sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (he : Low.Outer v)
    (hG : ∀ n, ∃ H : Matrix (Fin r) (Fin r) (Period.Separated.Quotient a.drift n),
      Hᵀ = H ∧ H * a.measured n w.increment = (a.measured n w.increment)ᵀ * H ∧
      H.map (Period.Separated.residue a.experiment.zero) = 1)
    (hu : 0 < u.val) (hs : u.val ≤ 1/10) (hb : b.val = u.val*(1/2))
    (hbu : b.val < u.val)
    (hX : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled F X v.val i) = F.slice o v.width i)
    (hY : ∀ (v : Wide) i, MvPowerSeries.constantCoeff (scaled G Y v.val i) = G.slice j v.width i)
    (hC : AnalyticAt ℝ C (base F G o j u.val))
    (ha : Match B L a.experiment.zero a.inverse (fun n => a.measured n w.increment) X Y u l C)
    (hD : ∃ g, AnalyticAt ℝ g (F.slice o u.width) ∧ Flow.Joint.Arc.Reads a.drift o X u g)
    : ∃ x : (Fin r → ℝ) → Table.Map F.Tone, AnalyticAt ℝ x 0 ∧ x 0 = F.slice o b.width ∧
      ∀ M i, Period.Magnetic.Germ.sample a.drift M (fun z => x z i) =
        Profile.reduce a.drift M (scaled F X b.val i) := by
  obtain ⟨g,hg₀,hr₀⟩ := hD
  obtain ⟨ρ,K,R,_,hR⟩ := Flow.Joint.exists_response B L u C hC
  have h₁ : (0:ℝ) < 1/2 := one_half_pos
  have h₂ : (1/2:ℝ) ≤ 1 := (half_lt_self one_pos).le
  obtain ⟨J,_,hP,hj,q,hL,hA⟩ :=
    ha.evaluate R hu h₁ h₂ hs hb hbu a.experiment.flat hX hY hC hR hg₀ hr₀
      a.marker (a.marker_normal 1) (fun _ _ => Flow.Joint.Arc.marker_speed a)
  have hn := Flow.Joint.increment_analytic G j B l hbu.le
  rw [hb] at hn
  have h' : ∀ n i, (q n).value 0 (fun x => left x i) =
      Profile.reduce a.drift n (scaled F X b.val i) := by
    intro n i
    simp only [Flow.Joint.left_apply]
    exact hL n (.inl i)
  obtain ⟨_,_,x,hx,h₀,hI⟩ := period_extension (R.rescale hu) s a w (Pi.basisFun ℝ (Fin r))
    h₁ h₂ hP hj q hν hS hp hQ he hn hG hA (g := left) (left.analyticAt _) h'
  refine ⟨x,hx,h₀.trans ?_,fun M i => force_sample a.experiment.zero (hI i) M⟩
  rw [← hb,base,Flow.Joint.left_pair]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
