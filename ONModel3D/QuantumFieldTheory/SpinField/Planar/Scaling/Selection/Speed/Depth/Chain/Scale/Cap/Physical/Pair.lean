module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Narrow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Measured
import Mathlib.Tactic.Linarith

/-! Use the short-period detector for the period equation and
read the second component of the very same insertion for the
physical expansion. No detector is postulated on the long period. -/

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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


variable {P : (Flow.Joint.Space F G) → ((Fin r → ℝ)) →L[ℝ] E} {N C : (Flow.Joint.Space F G) → ((Fin r → ℝ)) →L[ℝ] ((Fin r → ℝ))}
    {J : ((Fin r → ℝ)) ≃L[ℝ] E} {D : Table.Map F.Tone →L[ℝ] E}
    (R : Response ((Fin r → ℝ)) (Flow.Joint.cost F G) (cost_nonneg F G) (measurable_cost F G)
      (base F G o j) 0 u.val ρ K)
    (hu : 0 < u.val) (e : Basis (Fin r) ℝ E) (hη : 0 < η) (hη' : η ≤ 1)
    (hP : AnalyticAt ℝ P (base F G o j (u.val*η)))
    (hJ : P (base F G o j (u.val*η)) = J.toContinuousLinearMap)
    (q : ∀ n, Period.Magnetic.Direction.Evaluation
      (insertion (R.rescale hu) e hη hη' hP hJ) a.drift n a.experiment.zero)
    {I : F.Tone → MvPowerSeries (Fin r) ℝ} {U : G.Tone → MvPowerSeries (Fin r) ℝ}
    {d : ℕ → Modes v} {z₀ : ℕ → Table.Map G.Tone}

set_option maxHeartbeats 1200000 in
theorem of_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (he : Low.Outer v) (hn : AnalyticAt ℝ N (base F G o j (u.val*η)))
    (hG : ∀ n, ∃ H : Matrix (Fin r) (Fin r) (Period.Separated.Quotient a.drift n),
      Hᵀ = H ∧ H * a.measured n w.increment = (a.measured n w.increment)ᵀ * H ∧
      H.map (Period.Separated.residue a.experiment.zero) = 1)
    (hA : ∀ n, ∃ Z : Period.Metric.Change (Fin r) (Period.Separated.Quotient a.drift n),
      Z.val.map (Period.Separated.residue a.experiment.zero) = 1 ∧
      (∀ i k, Period.Metric.feedback Z (a.measured n w.increment) i k =
        (q n).value 0 (realRow e J P N i k)) ∧
      (∀ l (h : l ≤ n) (ψ : QuotientRing (Fin r) a.drift n →ₐ[ℝ] RealJet l),
        ((along h ψ).mapMatrix (Z.val * a.marker n)).mulVec (Period.Separated.speed ψ) = Period.Separated.speed ψ))
    (hR : R.map = field B L u C) (hc : C (base F G o j u.val) = 1)
    (hb : b.val = u.val*η) (hbu : b.val < u.val) (hg : u.val < γ) (hδ : 0 < δ)
    (ht : γ+2*δ ≤ 1)
    (hD : D.comp (B.flow b.val u.val (F.slice o b.width)) = J.toContinuousLinearMap)
    (hk : Flow.Joint.Detect.Covers I U)
    (hL : ∀ n i, (q n).value 0 (fun x => x i) =
      Period.Separated.project a.drift n (QuotientRing.read a.drift n (Sum.elim I U i)))
    (hd : ∃ x : ℕ → Modes v, Tendsto x atTop (𝓝 0) ∧ x =ᶠ[Depth.visit ν S p Q s₀ ℓ] d)
    (h₀ : Identify.Reads hν G u.val (mesh s₀ ℓ) z₀)
    (hr : ∀ Z : ((Fin r → ℝ)) → Table.Map G.Tone, AnalyticAt ℝ Z 0 → Z 0 = G.slice j b.width →
      (∀ i, complexSeries (Fin r) (U i) - scalar (fun x => Z x i) ∈
        forceIdeal (fun k => complexSeries (Fin r) (a.drift k))) →
      ∃ z ρ, Returns s a data u γ (G.widen b.val u.val ∘ Z ∘ s.orthonormalBasis.toBasis.equivFunL)
        ν S p H β s₀ ℓ z₀ z ρ d) :
    HasFieldLimit atBot (law ν S (probeUnit ν S p)) Q ∧ clusterLaws ν S p = {Q} := by
  have h' : ∀ n i, (q n).value 0 (fun x => right x i) =
      Period.Separated.project a.drift n (QuotientRing.read a.drift n (U i)) := by
    intro n i
    simp only [Flow.Joint.right_apply]
    exact hL n (.inr i)
  obtain ⟨ho,hm,ht'⟩ := period_extension (R.rescale hu) s a w e hη hη' hP hJ q
    hν hS hp hQ he hn hG hA (g := right) (right.analyticAt _) h'
  have hi := Flow.Joint.Detect.measured B L R hu e hη hη' hP hJ q (v := u)
    hR hc (hb.symm.le.trans hbu.le) hg (by linarith only [ht,hδ]) (hb.symm.le.trans_lt hbu)
    (D := D) (by rw [← hb]; exact hD) a.experiment.flat hk hL
  refine of_extension s a data hν hS hp hw hQ hℓ hβ hH hv ho hm hbu.le hg hδ ht
    (L := U) ?_ hi hd h₀ hr
  have hr' : right (base F G o j (u.val*η)) = G.slice j b.width := by
    rw [← hb,base,Flow.Joint.right_pair]
    rfl
  obtain ⟨Z,hZ,hZ₀,hrest⟩ := ht'
  exact ⟨Z,hZ,hZ₀.trans hr',hrest⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
