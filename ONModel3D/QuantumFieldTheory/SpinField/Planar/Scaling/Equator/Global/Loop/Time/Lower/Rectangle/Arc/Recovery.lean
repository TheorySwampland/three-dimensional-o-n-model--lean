module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Arc.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Slit.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Seam.Measured
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weak lattice loss for a curved slit recovers the full disk algebra.
Rigid covariance moves the smaller disk used in each finite test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Set Metric Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Entropy.PulseWord.Algebra
open NonGaussian (betaChi)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Ground H}
  {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot] {t : ℕ → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem circle_disk (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hrigid : PlanarRigid G.vacuum (planeNet G.net))
    (hpair : Pairs G.vacuum (planeNet G.net) t V) (hen : Enlargement G.vacuum (planeNet G.net) t V)
    (hnarrow : ∀ f : Curve, ∀ d : ℝ, 0 < d → Narrow f U (fun i => exp (t i)*d))
    {L r : ℝ} (hL : 0 < L) (hr : 0 < r) (hsmall : r < L/8) :
    planeNet G.net (ball 0 r) =
      planeNet G.net (ball 0 r \ sphere (↑(√(L^2-r^2)) : ℂ) L) := by
  let a := √(L^2-r^2)
  let A := ball (0 : ℂ) r
  let P := A \ sphere (a:ℂ) L
  let X := ball (0 : ℂ) (8*r) ∩ {z : ℂ | 4*r < ‖z‖}
  let I (E F : Set ℂ) := mutualInfo G.vacuum (planeNet G.net E) (planeNet G.net F)
  have hp : IsOpen P := isOpen_ball.sdiff isClosed_sphere
  have hP : P.Nonempty := by
    have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
    have hrL : r ≤ L := by linarith only [hL,hsmall]
    have ha₂ : a^2 = L^2-r^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hr.le hrL 2))
    have haL : a < L := (sq_lt_sq₀ ha₀ hL.le).mp (by rw [ha₂]; linarith only [sq_pos_of_pos hr])
    refine ⟨0,mem_ball_self hr,fun hs => ?_⟩
    change dist (0:ℂ) (a:ℂ) = L at hs
    rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha₀] at hs
    exact haL.ne hs
  have hx : IsOpen X := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  have hX : Sweep.Window X := ⟨hx.measurableSet,isBounded_ball.subset inter_subset_left⟩
  have hn : X.Nonempty := by
    refine ⟨((6*r:ℝ):ℂ),?_⟩
    have hnorm : ‖((6*r:ℝ):ℂ)‖ = 6*r := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) hr)]
    constructor
    · rw [mem_ball,dist_zero_right,hnorm]
      linarith only [hr]
    · change 4*r < ‖((6*r:ℝ):ℂ)‖
      rw [hnorm]
      linarith only [hr]
  have hDis : Disjoint (closure X) (closure A) := by
    have hAway : closure X ⊆ {z : ℂ | 4*r ≤ ‖z‖} :=
      closure_minimal (fun z hz => (show 4*r < ‖z‖ from hz.2).le)
        (isClosed_le continuous_const continuous_norm)
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have hlo : 4*r ≤ ‖z‖ := hAway hz
    have hhi := mem_closedBall.mp (closure_ball_subset_closedBall hz')
    rw [dist_zero_right] at hhi
    linarith only [hr,hlo,hhi]
  have hA : Sweep.Window A := window_ball 0 r
  have hPw : Sweep.Window P := ⟨hp.measurableSet,hA.bounded.subset sdiff_subset⟩
  have hFi := hpair.finite hV ht hΩ hx hX isOpen_ball hA hDis
  refine Seam.recover hΩ hm isOpen_ball hp hP sdiff_subset hx hX.bounded hn
    (hDis.symm.mono subset_closure subset_closure) hFi ?_
  intro B Y hB hBA hY hYX
  change I Y B ≤ I X P
  by_contra! hbad
  let ε := (I Y B - I X P)/4
  have hε : 0 < ε := by unfold ε; linarith only [hbad]
  obtain ⟨d,⟨hd,hdr⟩,hBd⟩ := circle_inner_disk hL hr hsmall hBA
  let c : ℂ := (a:ℂ) - ↑(√(L^2-d^2))
  let g (z : ℂ) := z+c
  let B' := g ⁻¹' B
  let Y' := g ⁻¹' Y
  let X' := g ⁻¹' X
  let P' := g ⁻¹' P
  let D := ball (0 : ℂ) d
  have hcont : Continuous g := continuous_id.add continuous_const
  have hiso : Isometry g := Isometry.of_dist_eq fun z w => dist_add_right z w c
  have hbound {E : Set ℂ} (hE : Bornology.IsBounded E) : Bornology.IsBounded (g ⁻¹' E) :=
    hiso.antilipschitzWith.isBounded_preimage hE
  have hBy := hA.bounded.subset (subset_closure.trans hBA)
  have hYy := hX.bounded.subset (subset_closure.trans hYX)
  have hYo : IsOpen Y' := hY.preimage hcont
  have hYw : Sweep.Window Y' := ⟨hYo.measurableSet,hbound hYy⟩
  have hXo : IsOpen X' := hx.preimage hcont
  have hXw : Sweep.Window X' := ⟨hXo.measurableSet,hbound hX.bounded⟩
  have hPo : IsOpen P' := hp.preimage hcont
  have hP'w : Sweep.Window P' := ⟨hPo.measurableSet,hbound hPw.bounded⟩
  have hY'X' : closure Y' ⊆ X' :=
    (hcont.closure_preimage_subset Y).trans (preimage_mono hYX)
  have hSep : Disjoint (closure Y') (closure D) := (hDis.preimage g).mono
    (hY'X'.trans (preimage_mono subset_closure))
    (closure_ball_subset_closedBall.trans
      ((circle_shift_room hL hd hdr hsmall).trans (preimage_mono subset_closure)))
  have hSepXP : Disjoint (closure X') (closure P') := (hDis.preimage g).mono
    (hcont.closure_preimage_subset X)
    ((hcont.closure_preimage_subset P).trans (preimage_mono (closure_mono sdiff_subset)))
  have hB'D : B' ⊆ D := by
    intro z hz
    have hh : z+c ∈ ball c d := hBd hz
    change z ∈ ball 0 d
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_right,sub_zero] using hh
  have hShift : PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) g := by
    simpa only [rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add] using hrigid 1 (-c)
  obtain ⟨u,hu,hU⟩ := hShift
  have hI {E F : Set ℂ} (hoE : IsOpen E) (hbE : Bornology.IsBounded E)
      (hoF : IsOpen F) (hbF : Bornology.IsBounded F) : I (g ⁻¹' E) (g ⁻¹' F) = I E F := by
    change mutualInfo G.vacuum (planeNet G.net (g ⁻¹' E)) (planeNet G.net (g ⁻¹' F)) = I E F
    rw [hU E hoE hbE,hU F hoF hbF]
    simpa only [hu] using mutualInfo_conjugate u hΩ (planeNet G.net E) (planeNet G.net F)
  obtain ⟨f,hGraph⟩ := circle_graph hL hd (hdr.trans hsmall)
  have hFar : Disjoint Y' (ball 0 (4*d)) :=
    circle_shift_far hL hd hdr hsmall (fun z hz => (hYX (subset_closure hz)).2)
  obtain ⟨e,he,_,ω,hω,hprice⟩ := sample_uniform hν ht f hd (hnarrow f d hd) hε
  let Z := keep f d e
  have hZ : Sweep.Window Z := window_keep f d e
  have hZP : closure Z ⊆ P' := circle_shift_keep hL hd hdr hsmall he hGraph
  have hD : Sweep.Window D := window_ball 0 d
  have hf := hpair.finite hV ht hΩ hYo hYw isOpen_ball hD hSep
  have hmono : I Y B ≤ I Y' D := by
    rw [← hI hY hYy hB hBy]
    exact hf.mutual_mono hΩ (hm.isotone hB'D)
  have hlo := (hpair ω hω hYo hYw isOpen_ball hD hSep).lower (Light.Patch.positive _ _)
    (Light.Patch.normalized _ _) hf (sub_lt_self _ hε)
  have hUpper : I X' P' < I X P + ε := by
    rw [hI hx hX.bounded hp hPw.bounded]
    exact lt_add_of_pos_right _ hε
  have hup := hen.upper hpair hV ht hΩ hω hYw hZ hXo hXw hPo hP'w hY'X' hZP hSepXP hUpper
  obtain ⟨p,hlo',hup',hc⟩ := (hlo.and (hup.and ((hprice hYw hFar).filter_mono hV))).exists
  change I Y' D - ε < Light.Patch.cost (test t ω Y') (test t ω D) p at hlo'
  change Light.Patch.cost (test t ω Y') (test t ω Z) p < I X P + ε at hup'
  change Light.Patch.cost (test t ω Y') (test t ω D) p -
    Light.Patch.cost (test t ω Y') (test t ω Z) p ≤ ε at hc
  unfold ε at hlo' hup' hc
  linarith only [hbad,hmono,hlo',hup',hc]

theorem circles (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (hΩ : ‖G.vacuum‖ = 1) (hm : PlanarLocal (planeNet G.net))
    (hr : PlanarRigid G.vacuum (planeNet G.net)) (hc : Notch.Compatible (planeNet G.net) G.net)
    (hpair : Pairs G.vacuum (planeNet G.net) t V) (hen : Enlargement G.vacuum (planeNet G.net) t V)
    (hn : ∀ f : Curve, ∀ d : ℝ, 0 < d → Narrow f U (fun i => exp (t i)*d))
    (L : ℝ) (hL : 0 < L) : CircleCover (planeNet G.net) L :=
  circle_cover hc hr hL fun _ hd hdL => circle_disk hν ht hV hΩ hm hr hpair hen hn hL hd hdL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
