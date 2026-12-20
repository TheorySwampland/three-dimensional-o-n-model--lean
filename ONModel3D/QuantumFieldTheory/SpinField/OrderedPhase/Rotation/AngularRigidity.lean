module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Angular
import NonzeroQFT.AngularStripTrace
import NonzeroQFT.AngularPeriod
import NonzeroQFT.AngularRigidity

/-! Specialization of the angular argument in NonzeroQFT.TwoPointTubeRotation
(lines 23–71 and 96–145 in the pinned dependency at 556d5061f6ba8ddf87e684cc077620ae24f5ca06).
Here the strip estimates and quarter turns are hypotheses on an arbitrary
real profile. The zero projection is fixed, including the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (planeRotation planeRotation_add planeRotation_zero coordinatePlaneRotation_mulVec_left
    coordinatePlaneRotation_mulVec_right coordinatePlaneRotation_mulVec_other
    angularVerticalStrip mem_angularVerticalStrip LocalAngularStripEstimate
    periodic_of_real_periodic entire_eq_of_quarterTurn_of_angular_bound
    exists_planeRotation_product)

variable {C : Point 2 → ℝ} {i j : Fin 3}

private theorem fixed_of_zero_projection (hij : i ≠ j) {x : Point 2}
    (hi : x i = 0) (hj : x j = 0) (t : ℝ) : (planeRotation i j t).mulVec x = x := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [planeRotation,coordinatePlaneRotation_mulVec_left hij,hi,hj]
  rcases eq_or_ne k j with rfl | hkj
  · simp [planeRotation,coordinatePlaneRotation_mulVec_right hij,hi,hj]
  · exact coordinatePlaneRotation_mulVec_other hki hkj _ _ _

private theorem exists_positive_turn (hij : i ≠ j) {x : Point 2} (hx : x i ≠ 0 ∨ x j ≠ 0)
    (s : ℝ) : ∃ k : ℕ, 0 < (planeRotation i j (s + k • (Real.pi/2))).mulVec x i := by
  let T := Real.pi / 2
  let z (k : ℕ) := (planeRotation i j (s + k • T)).mulVec x
  have hstep (k : ℕ) : z (k+1) i = -z k j ∧ z (k+1) j = z k i := by
    unfold z
    rw [succ_nsmul,← add_assoc,add_comm _ T,planeRotation_add hij,← Matrix.mulVec_mulVec]
    constructor
    · simp [T,planeRotation,coordinatePlaneRotation_mulVec_left hij]
    · simp [T,planeRotation,coordinatePlaneRotation_mulVec_right hij]
  by_contra! hn
  change ∀ k : ℕ, z k i ≤ 0 at hn
  have hz (k : ℕ) : z k i = 0 := by
    apply le_antisymm (hn k)
    have h := hn (k+1+1)
    rwa [(hstep (k+1)).1,(hstep k).2,neg_nonpos] at h
  have hj : z 0 j = 0 := by rw [← neg_eq_zero,← (hstep 0).1,hz]
  have he : x = z 0 := by
    have h := fixed_of_zero_projection hij (hz 0) hj (-s)
    simpa only [z,zero_smul,add_zero,Matrix.mulVec_mulVec,← planeRotation_add hij,
      neg_add_cancel,planeRotation_zero hij,Matrix.one_mulVec] using h
  exact hx.elim (fun h => h ((congrFun he i).trans (hz 0)))
    (fun h => h ((congrFun he j).trans hj))

private theorem strip_of_positive_turn (h : AngularCharts C) (hij : i ≠ j) {x : Point 2}
    (hx : x i ≠ 0 ∨ x j ≠ 0)
    (hp : Function.Periodic (fun t : ℝ => (C ((planeRotation i j t).mulVec x) : ℂ))
      (Real.pi/2)) :
    LocalAngularStripEstimate (fun t : ℝ => (C ((planeRotation i j t).mulVec x) : ℂ)) := by
  intro s
  obtain ⟨k,hpos⟩ := exists_positive_turn hij hx s
  let δ := k • (Real.pi/2)
  obtain ⟨r,B,F,hr,hB,hF,htrace,hbound⟩ := h i j hij x (s+δ) hpos
  have hm : Set.MapsTo (fun z : ℂ => z + δ) (angularVerticalStrip s r)
      (angularVerticalStrip (s+δ) r) := by
    intro z hz
    simpa only [mem_angularVerticalStrip,Complex.add_re,Complex.ofReal_re,
      add_sub_add_right_eq_sub] using hz
  refine ⟨r,B,fun z => F (z+δ),hr,hB,
    hF.comp ((differentiable_id.add_const _).differentiableOn) hm,?_,?_⟩
  · intro t ht
    have ht' : |t + δ - (s + δ)| < r := by simpa using ht
    dsimp only
    rw [← Complex.ofReal_add,htrace _ ht']
    exact (hp.nsmul k) t
  · intro z hz
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using hbound _ (hm hz)

theorem AngularCharts.plane (h : AngularCharts C)
    (hquarter : ∀ i j : Fin 3, i ≠ j → ∀ x, C ((planeRotation i j (Real.pi/2)).mulVec x) = C x)
    (hij : i ≠ j) (θ : ℝ) (x : Point 2) :
    C ((planeRotation i j θ).mulVec x) = C x := by
  by_cases hx : x i ≠ 0 ∨ x j ≠ 0
  · have hp := quarter_periodic hquarter hij x
    obtain ⟨F,B,hB,hF,hreal,hbound⟩ :=
      (strip_of_positive_turn h hij hx hp).entire (by positivity : 0 < Real.pi/2) hp
    have hr : Function.Periodic (fun t : ℝ => F (t : ℂ)) (Real.pi/2) :=
      fun t => (hreal _).trans ((hp t).trans (hreal _).symm)
    have hpF := periodic_of_real_periodic
      (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF) hr
    have hzero := hreal 0
    rw [Complex.ofReal_zero,planeRotation_zero hij,Matrix.one_mulVec] at hzero
    exact Complex.ofReal_injective ((hreal θ).symm.trans
      ((entire_eq_of_quarterTurn_of_angular_bound hB hF hpF hbound θ).trans hzero))
  · push Not at hx
    rw [fixed_of_zero_projection hij hx.1 hx.2 θ]

theorem AngularCharts.rotation (h : AngularCharts C)
    (hquarter : ∀ i j : Fin 3, i ≠ j → ∀ x, C ((planeRotation i j (Real.pi/2)).mulVec x) = C x)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1)
    (x : Point 2) : C (Q.mulVec x) = C x := by
  obtain ⟨a,b,c,rfl⟩ := exists_planeRotation_product hQ hd
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    h.plane hquarter (by decide : (1 : Fin 3) ≠ 2),
    h.plane hquarter (by decide : (0 : Fin 3) ≠ 1),
    h.plane hquarter (by decide : (1 : Fin 3) ≠ 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
