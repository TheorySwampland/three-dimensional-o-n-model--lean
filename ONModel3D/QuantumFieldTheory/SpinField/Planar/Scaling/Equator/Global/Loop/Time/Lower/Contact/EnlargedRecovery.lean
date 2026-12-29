module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.PairRecovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.FiniteControl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! The common fixed-window comparisons apply to the moving contact
through a fixed disk strictly between its limit radius and the outer one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open NonGaussian (betaChi)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
  {U : Ultrafilter ℕ} {V : Filter Light.Index}

theorem UpperOn.of_enlargement (hV : V ≤ Light.mesh U) (h : Enlargement Ω M t V) :
    UpperOn Ω M t U V := by
  intro ω hω s x hs R T r hR hT hr hRT
  obtain ⟨q,hqs,hqr⟩ := exists_between hr
  let D := ball (0:ℂ) q
  have hD : closure D ⊆ ball 0 r := closure_ball_subset_closedBall.trans
    (fun z hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hqr))
  obtain ⟨a,b,hinside⟩ := hT.inside
  have htd : Disjoint (closure T) (closedBall 0 r) :=
    Set.disjoint_left.mpr fun _ ha hb => (hinside ha).2 hb
  have htd' : Disjoint (closure T) (closure (ball (0:ℂ) r)) :=
    htd.mono le_rfl closure_ball_subset_closedBall
  have hsep : Disjoint R D := htd.mono ((subset_closure.trans hRT).trans subset_closure)
    (subset_closure.trans (hD.trans ball_subset_closedBall))
  have hTest := h ω hω hR (window_ball (0:ℂ) q) hT.open_set hT.window isOpen_ball
    (window_ball (0:ℂ) r) hRT hD htd'
  apply test_restrict hTest
  refine (Light.eventually_mesh.mpr ?_).filter_mono hV
  filter_upwards [hs.rexp.eventually_lt_const hqs] with i hi
  let N := exp (t i)
  have hN : 0 < N := exp_pos _
  have hWB := (window_ball (0:ℂ) q).magnify hN
  have hWA := hR.magnify hN
  have hd : Disjoint (magnify N R) (magnify N D) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have he' : w = z := (smul_right_injective ℂ hN.ne') he
    exact Set.disjoint_left.mp hsep hz (he' ▸ hw)
  have hc : center t x ω i 0 ⊆ test t ω D i 0 := by
    refine sites_mono hWB.bounded ?_ (ω i)
    change ball (0:ℂ) (N*exp (x i)) ⊆ magnify N (ball 0 q)
    intro z hz
    let w := N⁻¹ • z
    have hw : N • w = z := by simp [w,hN.ne']
    refine ⟨w,?_,hw⟩
    rw [mem_ball,dist_zero_right,← hw,norm_smul,Real.norm_of_nonneg hN.le] at hz
    rw [mem_ball,dist_zero_right]
    exact ((mul_lt_mul_iff_right₀ hN).mp hz).trans hi
  filter_upwards [Plane.Limit.eventually_layer (test t ω R i 0),
    Plane.Limit.eventually_layer (test t ω D i 0)] with n hA hB
  exact .of_forall fun _ => ⟨le_rfl,hc,sites_disjoint hWA hWB hd (ω i),Finset.union_subset hA hB⟩

variable [TopologicalSpace.SeparableSpace H]

/-- One pair of fixed-window comparisons yields the two contact laws on
the same set of good scales. -/
theorem finite_control_of_pairs [V.NeBot] (hν : IsFreeBoundaryState betaChi ν)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (hP : Pairs Ω (planeNet N) t V) (hE : Enlargement Ω (planeNet N) t V) :
    ∀ᵐ s : ℝ, Control (Plane.entropy ν) Ω N t U s ∧
      (StraightNet Ω (planeNet (Scale.units N s)) 1 →
        UniqueCFT.Entropy.FiniteArm.FiniteContact (Scale.units N s) Ω 1) :=
  finite_control hν hU hV ht hΩ hm (RecoveryOn.of_pairs hV hm hP) (UpperOn.of_enlargement hV hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
