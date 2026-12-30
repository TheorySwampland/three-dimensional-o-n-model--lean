module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.PairRecovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.ProbeRefinement
import Mathlib.Tactic.Linarith
import UniqueCFT.Entropy.Partition.Measurement

/-! The positive and negative information readings come from the
same digit record even when the temperature varies.
Every inner pair can be tested in the joint record of the moving
disk and the left probe, along the given refinement.
Enlarge the moving circle to a fixed separated disk. Monotonicity
of the volume record suffices after refining the digit coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Equator.Loop.Time
open Filter Set MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {b : ℕ → Length.Band} {Ω : H} {P Q X Y : VonNeumannAlgebra H}
  {l : Filter ℕ} {V : Filter Light.Index} [V.NeBot] {A C B : Light.Patch} {K : ℝ}

/-- The original measured charge bound holds at every chosen refinement.
Both physical estimates must be taken on that same refinement. -/
theorem charge_of_refinement (hV : V ≤ Light.mesh l) (hΩ : ‖Ω‖ = 1)
    (hp : Approximable P) (hx : Approximable X) (hy : Approximable Y)
    (hpy : Apart P Y) (hqx : Apart (join P Y) X) (hf : Light.Fitted l A C B)
    (hs : Light.Strong V (Patch.joint b A B) Ω X (join P Y))
    (hfin : FiniteInfo Ω X P)
    (hu : ∀ y : ℝ, mutualInfo Ω X P < y → ∀ᶠ u in V, Patch.cost b A C u < y)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ᶠ n in atTop,
      Light.reading (record (b i) n ∅) (A i n) (C i n) (B i n) ≤ K+ε) :
    chargeAt Ω P (join P Y) X ≤ ENNReal.ofReal K := by
  apply hfin.charge_le_of_matrix hΩ hp hx hy hpy hqx
  intro T hT hTX
  apply ENNReal.ofReal_mono
  by_contra! hn
  let δ := (mutualInfo Ω T (join P Y) - mutualInfo Ω X P - K)/4
  have hδ : 0 < δ := by unfold δ; linarith only [hn]
  have ha := hs.factor (Patch.positive b _ _) (Patch.normalized b _ _) hΩ hqx.symm
    hT hTX (sub_lt_self _ hδ)
  have hb := hu _ (lt_add_of_pos_right _ hδ)
  obtain ⟨_,ha',hb',hc'⟩ := (ha.and (hb.and ((Patch.approx b hf he δ hδ).filter_mono hV))).exists
  change mutualInfo Ω T (join P Y) - δ < Patch.cost b A B _ at ha'
  unfold δ at ha' hb' hc'
  linarith only [ha',hb',hc',hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Equator.Loop.Time
open Lower.Contact (test joint strong_interior inner_window fit_inner)
open scoped Topology
open Filter Set Metric Real UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.PulseWord.Algebra UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {N : Net H} {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index}

theorem recover {b : ℕ → Length.Band} (hV : V ≤ Light.mesh U)
    (hm : PlanarLocal (planeNet N)) (h : Pairs b Ω (planeNet N) t V)
    (ω : ℕ → Circle × ℂ) (hω : ∀ i, (ω i).2 ∈ cell)
    {s : ℝ} {x : ℕ → ℝ} (hx : Tendsto x U (𝓝 s))
    {L R : Set ℂ} (hL : IsOpen L) (hwL : Window L) (hR : IsOpen R) (hwR : Window R)
    (hd : Disjoint (closure R) (closedBall 0 (exp s) ∪ closure L)) :
    Light.Strong V (Patch.joint b (test t ω R) (joint t x ω L)) Ω
      (planeNet N R) (join (planeNet N (ball 0 (exp s))) (planeNet N L)) := by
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
  apply (Patch.strong_extend hSmall ?_).mono le_rfl (PulseWord.Algebra.join_le.mpr
    ⟨planeNet_monotone N subset_union_left,planeNet_monotone N subset_union_right⟩)
  refine (Light.eventually_mesh.mpr ?_).filter_mono hV
  filter_upwards [hSubset,hFit] with i hi hi'
  filter_upwards [hi'] with n hn
  exact .of_forall fun _ => ⟨(hi n).1,(hi n).2,hn.2.1,Finset.union_subset hn.2.2.1 hn.2.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Equator.Loop.Time
open Lower.Contact (test center)
open Filter Set Real Metric MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {b : ℕ → Length.Band}
    {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {t x : ℕ → ℝ}

theorem finite (hV : V ≤ Light.mesh U) (hprice : Price b t U) (hΩ : ‖Ω‖ = 1)
    (hp : Pairs b Ω M t V) : DiskFinite Ω M := by
  intro r R hR
  obtain ⟨_,_,hi⟩ := hR.inside
  have hd : Disjoint (closure R) (closedBall 0 r) :=
    Set.disjoint_left.mpr fun _ ha hb => (hi ha).2 hb
  exact hp.finite hV hprice hΩ isOpen_ball (window_ball 0 r) hR.open_set hR.window
    (hd.mono_right closure_ball_subset_closedBall).symm

theorem outer (hV : V ≤ Light.mesh U) (hprice : Price b t U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal M) (hp : Pairs b Ω M t V) (he : Enlargement b Ω M t V)
    {s r : ℝ} (hs : Tendsto x U (𝓝 s)) {ω : ℕ → Circle × ℂ} (hω : ∀ i, (ω i).2 ∈ cell)
    {R T : Set ℂ} (hR : Window R) (hT : DiskProbe r T) (hr : exp s < r)
    (hRT : closure R ⊆ T) {y : ℝ} (hy : diskReading Ω M r T < y) :
    ∀ᶠ i in V, Patch.cost b (test t ω R) (center t x ω) i < y := by
  obtain ⟨q,hqs,hqr⟩ := exists_between hr
  let D := ball (0:ℂ) q
  have hD : closure D ⊆ ball 0 r := closure_ball_subset_closedBall.trans
    (fun z hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hqr))
  obtain ⟨_,_,hinside⟩ := hT.inside
  have htd : Disjoint (closure T) (closedBall 0 r) :=
    Set.disjoint_left.mpr fun _ ha hb => (hinside ha).2 hb
  have htd' : Disjoint (closure T) (closure (ball (0:ℂ) r)) :=
    htd.mono le_rfl closure_ball_subset_closedBall
  have hsep : Disjoint R D := htd.mono ((subset_closure.trans hRT).trans subset_closure)
    (subset_closure.trans (hD.trans ball_subset_closedBall))
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  have hh := hm.locality (htd.mono subset_closure ball_subset_closedBall)
  have hu := he.upper hp hV hprice hΩ hω hR (window_ball (0:ℂ) q)
    hT.open_set hT.window isOpen_ball (window_ball (0:ℂ) r) hRT hD htd'
    ((mutual_swap hΩ hh).trans_lt hz)
  suffices h : ∀ᶠ j in Light.mesh U,
      Patch.cost b (test t ω R) (center t x ω) j - Patch.cost b (test t ω R) (test t ω D) j <
        y-z by
    filter_upwards [hu,h.filter_mono hV] with j hj hj'
    linarith only [hj,hj']
  apply Light.eventually_mesh.mpr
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
  filter_upwards [Equator.Plane.Limit.eventually_layer (test t ω R i 0),
    Equator.Plane.Limit.eventually_layer (test t ω D i 0)] with n hA hB
  have hj : Disjoint (test t ω R i n) (test t ω D i n) := sites_disjoint hWA hWB hd (ω i)
  have hi : center t x ω i n ⊆ test t ω D i n := hc
  have hsmall := Patch.limit b i n (hj.mono_right hi) hA (hi.trans hB)
  have hlarge := Patch.limit b i n hj hA hB
  exact (hsmall.sub hlarge).eventually_lt_const
    ((sub_nonpos.mpr ((record_law (b i) n).mono (Finset.empty_subset _) (Finset.Subset.refl _) hi hj)).trans_lt
      (sub_pos.mpr hzy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
