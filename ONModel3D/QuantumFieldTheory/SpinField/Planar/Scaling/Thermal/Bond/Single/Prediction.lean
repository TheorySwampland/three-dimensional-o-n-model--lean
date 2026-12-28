module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Cut

/-! The one-sided estimate for bounded magnetic probes controls
the conditional norm of an unbounded, rescaled inner dipole.
The truncation is chosen before passing to any realizing sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B δ : ℝ} {v w : Magnetic Q}

def Tested (v : Magnetic Q) (r B : ℝ) : Prop :=
  ∀ Y : Test, Outside r Y → ⟪v,probe Q Y⟫_ℝ ≤ B * ‖probe Q Y‖

theorem Tested.cost (h : Tested v r B) : Cost v r (B^2) := by
  intro Y hY
  nlinarith only [h Y hY,sq_nonneg (B-‖probe Q Y‖)]

theorem Tested.close (h : Tested v r B) (he : ‖v-w‖ ≤ δ) : Tested w r (B+δ) := by
  intro Y hY
  rw [norm_sub_rev] at he
  have hb := (real_inner_le_norm (w-v) (probe Q Y)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [inner_sub_left] at hb
  rw [add_mul]
  linarith only [h Y hY,hb]

theorem Tested.of_outer (hw : ‖w‖ ≤ B)
    (h : ∀ Y : Test, Outside r Y → ⟪v,probe Q Y⟫_ℝ = ⟪w,probe Q Y⟫_ℝ) : Tested v r B := by
  intro Y hY
  rw [h Y hY]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

theorem Barrier.predict (hb : Barrier ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) Q)
    (X : Pulse) (hs : X.supported a) (ha : 0 < a) (ha' : a < 1/8)
    (hr : 1/8 < r) (hr' : r < 1/4) (hB : 0 ≤ B)
    (h : Tested (X.value (integrableWords_of_limit hl)) r B) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      ‖predicted ν (width 1 (u i)) (X.actual ν hS f (reciprocal (u i) (hu i)))‖ ≤ B + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hc,hc'⟩ := X.cut (integrableWords_of_limit hl) hδ
  have hg := hb u hu ht Q hl (X.trim n) a r _ (X.annular hs n) ha ha' hr hr'
    (h.close hc.le).cost _ (sq_pos_of_pos hδ)
  filter_upwards [hg,hc' ν hS f u hu hl] with i hi hi'
  let b := reciprocal (u i) (hu i)
  let F := X.actual ν hS f b
  let T := sample ν hS f b (X.trim n)
  let R := width 1 (u i)
  have hT : ‖predicted ν R T‖ ≤ B + δ + δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
    exact hi.trans (by nlinarith only [mul_nonneg (show 0 ≤ B+δ by positivity) hδ.le])
  refine (norm_le_norm_sub_add _ (predicted ν R T)).trans ?_
  have hw : ‖vector ν F - vector ν T‖ < δ := hi'
  have hd := (predict_contraction hν R F T).trans hw.le
  exact (add_le_add hd hT).trans_eq (by unfold δ; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
end
