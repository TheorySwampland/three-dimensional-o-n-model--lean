module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ExtendTrial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.FitInner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Gap

/-! Two fixed-window realizations suffice for the moving disk and the
adjoining arm, through the same finite mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Metric Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index}

theorem RecoveryOn.of_pairs (hV : V ≤ Light.mesh U) (hm : PlanarLocal (planeNet N))
    (h : Pairs Ω (planeNet N) t V) : RecoveryOn Ω (planeNet N) t U V := by
  intro ω hω s x hx L R hL hwL hR hwR hd
  have hop : Disjoint R (ball 0 (exp s) ∪ L) := hd.mono subset_closure
    (union_subset_union ball_subset_closedBall subset_closure)
  apply strong_interior hm isOpen_ball hL hR hop
  intro D A B hD hA hB hDD hAL hBR
  have hwD : Window D := ⟨hD.measurableSet,isBounded_ball.subset (subset_closure.trans hDD)⟩
  have hwA : Window A := ⟨hA.measurableSet,hwL.bounded.subset (subset_closure.trans hAL)⟩
  have hwB : Window B := ⟨hB.measurableSet,hwR.bounded.subset (subset_closure.trans hBR)⟩
  have hd' : Disjoint (closure B) (closure (D ∪ A)) := by
    rw [closure_union]
    exact hd.mono (hBR.trans subset_closure)
      (union_subset_union (hDD.trans ball_subset_closedBall) (hAL.trans subset_closure))
  have hSmall := h ω hω hB hwB (hD.union hA) (hwD.union hwA) hd'
  have hSubset := inner_window (t := t) (ω := ω) hx hwL hwR hDD hAL hBR
  have hFit := fit_inner (t := t) (ω := ω) hx hwL hwR hd
  apply (strong_extend hSmall ?_).mono le_rfl (PulseWord.Algebra.join_le.mpr
    ⟨planeNet_monotone N subset_union_left,planeNet_monotone N subset_union_right⟩)
  refine (Light.eventually_mesh.mpr ?_).filter_mono hV
  filter_upwards [hSubset,hFit] with i hi hi'
  filter_upwards [hi'] with n hn
  exact .of_forall fun _ => ⟨(hi n).1,(hi n).2,hn.2.1,Finset.union_subset hn.2.2.1 hn.2.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
