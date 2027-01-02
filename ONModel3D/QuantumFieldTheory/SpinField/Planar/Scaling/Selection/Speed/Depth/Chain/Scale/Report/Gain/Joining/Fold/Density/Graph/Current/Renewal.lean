module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Rows

/-! Retain the normalized middle row during renewal, so the complete measured column can be recovered from the projected response by the actual analytic solution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series Network
open Move Secant
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {X G K V Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {p : Family ℕ X Z} {o : Z} {u : Family ℕ X X}
    {U : Family ℕ X (X →L[ℝ] K)} {J : K →L[ℝ] G} {C : G →L[ℝ] K}
    {k : ℕ} {m : ℕ → V →L[ℝ] K →L[ℝ] K} {c : ℕ → ℝ} {rates : Z → V}
    {a : Family ℕ X V} {Q : Family ℕ X (Flow.Seq (X →L[ℝ] X))}
    {e : Chart.Equation o G (Rows (Flow.Seq (G →L[ℝ] K)) G K) (Rows (Flow.Seq (G →L[ℝ] K)) G K)}
    {b : FormalMultilinearSeries ℝ Z (G →L[ℝ] K)}

theorem recover (hm : ∀ n, ‖m n‖ ≤ c n) (hc : Summable c)
    (hb : e.base = (Flow.gather hm hc (rates o),C,0))
    (hs : ∀ y, e.map y = (y.1,y.2.1 - y.1 (Flow.spread y.2.1 (period_power k y.2.2)),J.comp y.2.1))
    (he : ∀ᶠ x in 𝓝 o, e.rhs x = (Flow.gather hm hc (rates x),0,1))
    (hJ : J.comp C = 1) (D : X ≃L[ℝ] G)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (hu : BoundedCoeff l u) (h₀ : ∀ n, origin (u n) = d n)
    (h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0))
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hv : ContinuousAt rates o) (ha : Evaluates l w p rates a)
    (hQ : Evaluates l w (derivative u) (period_power k) Q)
    (hU : BoundedCoeff l U) (hU' : BoundedCoeff l (fun n => U (n+1)))
    (ht : Translates l w d U (fun n => U (n+1)))
    (hU₀ : Tendsto (fun n => origin (U n)) l (𝓝 (C.comp D.toContinuousLinearMap)))
    (hr : Modulo l w u U (gather_update hm hc a U Q))
    (hf : HasFPowerSeriesAt (fun z => (e.solution z).2.1) b o) :
    Modulo l w u U (atTable b o p ⋄ outer_response J U) := by
  let R := outer_response J U
  have hR₀ : Tendsto (fun n => origin (R n)) l (𝓝 D.toContinuousLinearMap) := by
    have h := ((ContinuousLinearMap.compL ℝ X K G J).continuous.tendsto _).comp hU₀
    change Tendsto (fun n => J.comp (origin (U n))) l
      (𝓝 (J.comp (C.comp D.toContinuousLinearMap))) at h
    rw [← ContinuousLinearMap.comp_assoc,hJ] at h
    exact h.congr fun n => (outer_origin _ _ n).symm
  obtain ⟨hi,hR,hR',htr,hc₀⟩ := response_of_outer hw hd hU hU' ht hJ D.injective hU₀
  have hx := D.toLinearEquiv.finrank_eq
  have hdu : (fun n => origin (u n)) =O[l] w := by rwa [show _ = d from funext h₀]
  have htr' : Translates l w (fun n => origin (u n)) R (fun n => R (n+1)) := by
    rw [show _ = d from funext h₀]
    exact htr
  obtain ⟨L,hL,hL₀,_,hdef⟩ := actual_period hw hu hdu h₁ hR hR' htr' hi hx
  obtain ⟨T,hT,hT₀,ht',hn⟩ := normalized_column hw hdu hx hU hi hc₀
  obtain ⟨P,hP,hfold⟩ := normalized_renewal hm hc D hw hdu ha.bounded (ha.limit ho hw.zero hv)
    hT hT₀ hR hi hR₀ (bounded_deriv hu) h₁ hL hL₀ hdef ht' hQ hr
  let M : V →L[ℝ] Flow.Update G K := Flow.gather hm hc
  have hm' := normalized (U := fun x => M (rates x)) hw hdu hp ho hb hs he
    (M.continuous.continuousAt.comp hv) (eval_map (B := Flow.Update G K) M ha) hT hT₀
    hL hL₀ hP hn hfold hf
  exact (ht'.symm.modulo u).trans (hm'.before hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current
end
