module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.CutRefinement
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Select
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select one placement for the moving temperature and radius.
The two bounded arm probes may be chosen after the placement.
A single countable exceptional set works for every arm and moving
radius. All recovery and enlarged tests use the same refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Filter MeasureTheory Set Real Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Loop.Time
open Lower.Contact (pick)
open scoped Topology

variable {b : ℕ → Length.Band} {t x : ℕ → ℝ}
    {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

/-- Return from relative arm lengths to physical lengths held fixed
while the common radius varies. -/
theorem contact_limit
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun i => contact (entropy (b i)) (exp (t i) * exp (x i))
      (exp (t i) * (u * exp s)) (exp (t i) * (v * exp s))) U
      (𝓝 (e u + e v - e (u+v))) := by
  let a (w : ℝ) (i : ℕ) := w * exp s / exp (x i)
  have ha (w : ℝ) : Tendsto (a w) U (𝓝 w) := by
    have h := (tendsto_const_nhds (x := w * exp s)).div hx.rexp (exp_pos s).ne'
    rwa [mul_div_cancel_right₀ _ (exp_pos s).ne'] at h
  have h := ((he hu _ (ha u)).add (he hv _ (ha v))).sub
    (he (add_pos hu hv) _ ((ha u).add (ha v)))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  rw [← Equator.Window.Pulse.Tube.contact_eq (strip (b i))
    (show 0 ≤ a u i by unfold a; positivity) (show 0 ≤ a v i by unfold a; positivity)]
  simp only [a, exp_add, mul_assoc, mul_div_cancel₀ _ (exp_pos _).ne']

theorem select (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
      ∀ δ > (0:ℝ), ∀ᶠ i in U,
        sampleContact (entropy (b i)) (exp (t i)*exp (x i)) (exp (t i)*(u*exp s))
          (exp (t i)*(v*exp s)) (ω i) < e u + e v - e (u+v) + δ := by
  choose ω hω hw using fun i : ℕ => pick (entropy (b i)) (exp (t i)*exp (x i))
    (exp (t i)*(u*exp s)) (exp (t i)*(v*exp s))
    (show 0 < 1 / ((i:ℝ)+1) by positivity)
  refine ⟨ω,hω,fun δ hδ => ?_⟩
  have h := (contact_limit hx he hu hv).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU)
  rw [add_zero] at h
  exact (h.eventually_lt_const (lt_add_of_pos_right _ hδ)).mono fun i hi => (hw i).trans hi

private theorem tendsto_reading (β : Length.Band) (N r : ℝ)
    (L R : Set ℂ) (ω : Circle × ℂ) :
    Tendsto (fun n => Light.reading (record β n ∅) (sites ω (magnify N R))
      (sites ω (ball 0 (N*r))) (sites ω (ball 0 (N*r) ∪ magnify N L))) atTop
      (𝓝 (probeJoint (entropy β) N r L R ω - probeDisk (entropy β) N r R ω)) := by
  have h := partition β
  rw [show probeJoint (entropy β) N r L R ω - probeDisk (entropy β) N r R ω =
      Light.reading (entropy β) (sites ω (magnify N R))
        (sites ω (ball 0 (N*r))) (sites ω (ball 0 (N*r) ∪ magnify N L)) by
    simp only [probeJoint,probeDisk,Partition.sampleInfo,cmi,Finset.union_empty,
      Finset.empty_union,Light.reading]
    ring]
  exact ((h.read _).sub (h.read _)).sub ((h.read _).sub (h.read _))

private theorem probes {L R : Set ℂ}
    (hp : ArmProbe (exp s) (u*exp s) (v*exp s) L R)
    (hx : Tendsto x U (𝓝 s)) (hu : 0 < u) (hv : 0 < v) (t : ℕ → ℝ) :
    ∀ᶠ i in U, ∀ S, Submodular S → ∀ ω,
      probeJoint S (exp (t i)) (exp (x i)) L R ω -
        probeDisk S (exp (t i)) (exp (x i)) R ω ≤
      sampleContact S (exp (t i)*exp (x i)) (exp (t i)*(u*exp s))
        (exp (t i)*(v*exp s)) ω := by
  have hT : ∀ᶠ i in U, 0 < exp (t i) := .of_forall fun _ => exp_pos _
  have hl := eventually_magnify_subset_wing hp.left hp.left_inside hx.rexp hT
  have hr := eventually_magnify_subset_wing hp.right hp.right_inside hx.rexp hT
  filter_upwards [hl,hr,hT] with i hl hr hi S h ω
  simp only [mul_neg,mul_zero] at hl hr
  rw [probe_difference S hi hp.left]
  have h₁ := window_wing (exp (t i)*exp (x i)) (-(exp (t i)*(u*exp s))) 0
  have h₂ := window_wing (exp (t i)*exp (x i)) 0 (exp (t i)*(v*exp s))
  exact h.cmi_mono (sites_mono h₁.bounded hl ω) (sites_mono h₂.bounded hr ω)
    (sites_disjoint h₁ h₂ (wing_disjoint _ (by positivity) (by positivity)) ω)

/-- The pose is fixed before either of the compact interior tests. -/
theorem place (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
    ∀ {L R : Set ℂ}, ArmProbe (exp s) (u*exp s) (v*exp s) L R →
      ∀ δ > (0:ℝ), ∀ᶠ i in U, ∀ᶠ n in atTop,
        Light.reading (record (b i) n ∅) (sites (ω i) (magnify (exp (t i)) R))
          (sites (ω i) (ball 0 (exp (t i)*exp (x i))))
          (sites (ω i) (ball 0 (exp (t i)*exp (x i)) ∪ magnify (exp (t i)) L)) ≤
          e u + e v - e (u+v) + δ := by
  obtain ⟨ω,hω,hw⟩ := select hU hx he hu hv
  refine ⟨ω,hω,?_⟩
  intro L R hp δ hδ
  filter_upwards [hw δ hδ,probes hp hx hu hv t] with i hi hi'
  exact ((tendsto_reading (b i) _ _ _ _ (ω i)).eventually_lt_const
    ((hi' _ (strip (b i)).submod (ω i)).trans_lt hi)).mono fun _ hn => hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Equator.Loop.Time
open Lower.Contact (fit exhausts index)
open Filter Set MeasureTheory Metric Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Net)
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {b : ℕ → Length.Band} {t x : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {s u v : ℝ} {e : ℝ → ℝ}

private theorem charge_inner (hprice : Price b t U)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) (hΩ : ‖Ω‖ = 1)
    (hm : PlanarLocal (planeNet N)) (hP : Pairs b Ω (planeNet N) t V)
    (hE : Enlargement b Ω (planeNet N) t V)
    (hf : DiskFinite Ω (planeNet N)) (hs : RegularRadius Ω (planeNet N) (exp s))
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit b t U x e)
    (hu : 0 < u) (hv : 0 < v) {L R : Set ℂ}
    (hp : ArmProbe (exp s) (u*exp s) (v*exp s) L R) (hL : IsOpen L) :
    let P := planeNet N (ball 0 (exp s))
    chargeAt Ω P (join P (planeNet N L)) (planeNet N R) ≤ ENNReal.ofReal (e u + e v - e (u+v)) := by
  dsimp only
  obtain ⟨ω,hω,hplace⟩ := place hU hx he hu hv
  have hA : IsOpen (rightArm (exp s) (v*exp s)) := by
    rw [← rightAt_zero]
    exact isOpen_rightAt _ _ _
  obtain ⟨p,hp₁,hp₂⟩ := index hA hp.right.bounded.isCompact_closure hp.right_inside
  obtain ⟨T,hT,hTp,hTi,hreg⟩ := hs.exists_probe hΩ hm.isotone hf (exp_pos _) hp₂
  have hR' := subset_closure.trans (hp₁.trans hTp)
  have hDT : DiskProbe (exp s) T := ⟨exp_pos _,hT,0,v*exp s,hTi⟩
  have hprobe : ArmProbe (exp s) (u*exp s) (v*exp s) L T :=
    ⟨hp.left,hDT.window,hp.left_inside,hTi⟩
  have htd : Disjoint (closure T) (closedBall 0 (exp s)) :=
    Set.disjoint_left.mpr fun _ hz hh => (hTi hz).2 hh
  have hlt : Disjoint (closure L) (closure T) :=
    (left_right_disjoint _ (mul_pos hu (exp_pos _)).le (mul_pos hv (exp_pos _)).le).mono hp.left_inside hTi
  have hld : Disjoint (ball 0 (exp s)) L := Set.disjoint_left.mpr fun _ hz hy =>
    (hp.left_inside (subset_closure hy)).2 (ball_subset_closedBall hz)
  have hta := hm.locality (htd.mono subset_closure ball_subset_closedBall)
  have hstrong := recover hV hm hP ω hω hx hL hp.left hT hDT.window
    (disjoint_union_right.mpr ⟨htd,hlt.symm⟩)
  refine (chargeAt_mono Ω _ _ (hm.isotone hR')).trans ?_
  refine charge_of_refinement hV hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ hT hDT.window.bounded) (hm.matrix _ hL hp.left.bounded) (hm.locality hld)
    (hta.symm.join_left (hm.locality (hlt.mono subset_closure subset_closure)))
    (fit t ω hx hu hv hprobe) hstrong ((hf hDT).swap hΩ hta.symm) ?_ (hplace hprobe)
  intro y hy
  rw [mutual_swap hΩ hta] at hy
  obtain ⟨r,Q,hr,hTQ,hQ,hy'⟩ := hreg y hy
  exact outer hV hprice hΩ hm hP hE hx hω hDT.window hQ hr hTQ hy'

theorem bounded_contact (hprice : Price b t U)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U)
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal (planeNet N))
    (hP : Pairs b Ω (planeNet N) t V) (hE : Enlargement b Ω (planeNet N) t V) :
    ∀ᵐ s : ℝ, Upper b Ω N t U s := by
  let M := planeNet N
  have hf := finite hV hprice hΩ hP
  have hc := hf.countable_exception hΩ hm.isotone
  filter_upwards [ae_iff.mpr ((hc.preimage exp_injective).measure_zero volume)] with s hs
  intro x hx e he u v hu hv
  let A := leftArm (exp s) (u*exp s)
  let B := rightArm (exp s) (v*exp s)
  let D := ball (0:ℂ) (exp s)
  have ha : IsOpen A := by unfold A; rw [← leftAt_zero]; exact isOpen_leftAt _ _ _
  have hb : IsOpen B := by unfold B; rw [← rightAt_zero]; exact isOpen_rightAt _ _ _
  obtain ⟨L,hl,hl',hi⟩ := exhausts N Ω A ha (M D)
  obtain ⟨R,hr,hr',hj⟩ := exhausts N Ω B hb (M D)
  have ha' : Bornology.IsBounded A := (window_openWing ..).bounded
  have hb' : Bornology.IsBounded B := (window_openWing ..).bounded
  have hL (i) : L i ⊆ A := subset_closure.trans (hl' i)
  have hR (i) : R i ⊆ B := subset_closure.trans (hr' i)
  have hda : Disjoint D A := Set.disjoint_left.mpr fun _ hd ha => ha.2 (ball_subset_closedBall hd)
  have hdb : Disjoint D B := Set.disjoint_left.mpr fun _ hd hb => hb.2 (ball_subset_closedBall hd)
  have hab : Disjoint A B := left_right_disjoint _ (mul_pos hu (exp_pos _)).le
    (mul_pos hv (exp_pos _)).le
  rw [cutContact,diskAt_zero,leftAt_zero,rightAt_zero]
  apply charge_le_of_exhaustion hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix B hb hb') (fun i => hm.matrix _ (hl i) (ha'.subset (hL i)))
    (fun i => hm.matrix _ (hr i) (hb'.subset (hR i))) (fun i => hm.isotone (hL i))
    (fun i => hm.isotone (hR i)) hi hj (hm.locality hda)
    ((hm.locality hdb).join_left (hm.locality hab))
  intro i j
  exact charge_inner hprice hU hV hΩ hm hP hE hf hs hx he hu hv
    ⟨⟨(hl i).measurableSet,ha'.subset (hL i)⟩,
      ⟨(hr j).measurableSet,hb'.subset (hR j)⟩,hl' i,hr' j⟩ (hl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
