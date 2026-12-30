module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Fixed

/-! A reducing multiplier commutes with every bounded local operator fixed by
the magnetic stabilizer. The stabilizer itself respects the radial heat. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Threshold (Fiber level)
open Equator.Loop.Time.Light.Symmetry
open UniqueCFT.Geometry.Wedge (conjugate)
open UniqueCFT.Modular.Inclusion (mirror)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : UniqueCFT.Geometry.Wedge.Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {j : E →ₗᵢ[ℂ] H}

variable (S : Stage M D P Ω J C l p) (hA : Ambient Ω M)
    (hD : Magnetic Ω M j D)

include S hD in
theorem stabilizer_rigid (u : stabilizer M j) :
    (∀ t x, u.val (l t x) = l t (u.val x)) ∧ ∀ a, 0 ≤ a → ∀ x, u.val (p a x) = p a (u.val x) :=
  S.rigid _ (hD.fixed u.property) (fun _ _ => (mem_stabilizer.mp u.property).2 _ Metric.isOpen_ball)

include S hD in
theorem stabilizer_radial
    (hi : ∀ u : stabilizer M j, ∀ x, J.act (u.val x) = u.val (J.act x))
    (u : stabilizer M j) (x) : u.val (unitRadial J l p x) = unitRadial J l p (u.val x) := by
  obtain ⟨hl,hp⟩ := stabilizer_rigid S hD u
  have ha : 0 ≤ (1 - Real.exp (-1)) / (1 + Real.exp (-1)) :=
    div_nonneg (sub_nonneg.mpr unit_mem.2.le) (add_nonneg zero_le_one unit_mem.1.le)
  rw [unitRadial,radial_apply,radial_apply,J.push_apply,J.push_apply,← hi,hp _ ha,← hi,hl,hp _ ha]

include S hA hD in
theorem local_commute (g : Geometric D J C l) (h : Heated M D P C (unitRadial J l p) m)
    (hf : Frames Ω M j D)
    (ha : Axes (fun r => M (disc r)) Ω l p (fun a => J.push (p a)))
    {q : H →L[ℂ] H} (hq : q ∈ D) (hp : IsStarProjection q) (hc : Commute q (unitRadial J l p))
    {B : Set ℂ} (hb : Bornology.IsBounded B)
    {X : H →L[ℂ] H} (hx : X ∈ M B) (hx' : ∀ u : stabilizer M j, u.val.conjStarAlgEquiv X = X) :
    Commute q X := by
  obtain ⟨r,hr,hr'⟩ := hb.subset_ball_lt 0 0
  let t := -Real.log r
  let Y := (l t).conjStarAlgEquiv X
  have hy : Y ∈ M (disc 1) := by
    have hy := ha.dilate t r hr X (hA.generated.mono hr' hx)
    rwa [show Real.exp t * r = 1 by rw [show t = -Real.log r from rfl,Real.exp_neg,Real.exp_log hr,inv_mul_cancel₀ hr.ne']] at hy
  have horbit (Z : H →L[ℂ] H) (hz : ∀ u : stabilizer M j, u.val.conjStarAlgEquiv Z = Z) :
      (l t).conjStarAlgEquiv Z Ω ∈ closure (Set.range fun A : D => A.val Ω) := by
    rw [hD.span,← hD.fixed_iff hA hf]
    intro u
    have hΩ := hD.fixed u.property
    have he := DFunLike.congr_fun (hz u) Ω
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show u.val.symm Ω = Ω from u.val.symm_apply_eq.mpr hΩ.symm] at he
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (l t).symm Ω = Ω from (l t).symm_apply_eq.mpr (S.fixed t).symm,
      (stabilizer_rigid S hD u).1,he]
  have hs : star Y Ω ∈ closure (Set.range fun A : D => A.val Ω) := by
    rw [show star Y = (l t).conjStarAlgEquiv (star X) from (map_star _ _).symm]
    exact horbit _ (fun u => by rw [map_star,hx'])
  have hY : Commute q Y := by
    refine ha.commute (fun _ _ _ hle => hA.generated.mono (Metric.ball_subset_ball hle))
      hD.masa.ge ?_ hq hp.isSelfAdjoint (fun _ h₁ => ContinuousLinearMap.ext (h.commute_heat S g hq hp hc h₁.le))
      (fun _ h₁ => h.commute_push S g hq hp hc h₁.le) hy (horbit X hx') hs
    intro Q hQ
    refine hD.localize Q fun A _ hA' Z hz hz' => ?_
    obtain ⟨b,hb,hb'⟩ := hA'.subset_ball_lt 0 0
    exact hQ b hb Z (hA.generated.mono hb' hz) hz'
  refine ContinuousLinearMap.ext fun x => (l t).injective ?_
  have he := DFunLike.congr_fun hY.eq (l t x)
  change q (Y (l t x)) = Y (q (l t x)) at he
  unfold Y at he
  rw [h.commute_scale S g hq hp hc,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply,h.commute_scale S g hq hp hc] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Invariant
