module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Reflection

/-! Reflect the coupling on both sides. Testing the two exponential
limits against one another identifies the normalizer without assuming
that a conditional expectation commutes with the field limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config reflect)
open Planar.Recovery.Plane (Realization mirror_preserving phase)
open Planar.Recovery.Plane.Sample (turn mirror)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_apply)
open QFTInfra.Foundation (Point)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {ν : ProbabilityMeasure Config} {Q : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Collision.UnitFn} {a : ℕ → Spacing}

theorem reflect_turn : reflect = turn := by
  funext σ i
  change σ (Function.update i 0 (-i 0)) = σ (Function.update i 0 (2*0 - i 0))
  rw [mul_zero,zero_sub]

theorem preserving (hν : IsFreeBoundaryState betaChi ν) :
    MeasurePreserving reflect ν.toMeasure ν.toMeasure := by
  rw [reflect_turn]
  exact Stiffness.Markov.mirror_preserving NonGaussian.Threshold.betaChi_pos (Planar.Recovery.Plane.phase hν) 0 0

theorem reflected (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q)) :
    Realization ρ ν.toMeasure Q (fun n => reflect ∘ π n) (zeroMirror ∘ G)
      (fun n => Planar.Recovery.Strong.Mesh.field S z (a n)) := by
  refine ⟨fun n => (preserving hν).comp (r.mesh n),
    (mirror_preserving hν hS hl).comp r.field,r.measurable,fun f => ?_⟩
  simp only [Function.comp_apply,reflect_turn,mirror hS,zeroMirror_apply]
  exact r.limit _

theorem pull_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {f : Ξ → Ω} {g : Ω → Ω'}
    (hf : MeasurePreserving f ρ P) (hg : MeasurePreserving g P P') (x : Lp ℂ 2 P') :
    Planar.Recovery.Plane.Embedding.pull (hg.comp hf) x = Planar.Recovery.Plane.Embedding.pull hf (Planar.Recovery.Plane.Embedding.pull hg x) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ (hg.comp hf)).trans
    ((hf.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving _ hg)).symm.trans
      (Lp.coeFn_compMeasurePreserving _ hf).symm)

variable {H : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure} {w : Collision.UnitFn}

theorem norm_inner (hν : IsFreeBoundaryState betaChi ν) (w : Collision.UnitFn)
    (d : Spacing) (hk : HasCompactSupport H) :
    normalizer w d ν H =
      √(RCLike.re ⟪Planar.Recovery.Plane.Embedding.pull (preserving hν) (input w d ν hk),input w d ν hk⟫) := by
  rw [normalizer,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  have he : ⇑(Planar.Recovery.Plane.Embedding.pull (preserving hν) (input w d ν hk)) =ᵐ[ν.toMeasure]
      fun σ => (Real.exp (source w d H (reflect σ)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving (input w d ν hk) (preserving hν)).trans
    ((preserving hν).quasiMeasurePreserving.ae_eq_comp (input_ae w d ν hk))
  filter_upwards [he,input_ae w d ν hk] with σ h₁ h₂
  rw [h₁,h₂,Real.exp_add,RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,
    RCLike.re_eq_complex_re,Complex.ofReal_re]

theorem pull_limit (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S z (a n)))
    (hk : HasCompactSupport H) (hm : MemLp (fun ω => Real.exp (X ω)) 2 Q.toMeasure)
    (h : Tendsto (fun j => ∫ ξ, (Real.exp (source w (a j) H (π j ξ)) -
      Real.exp (X (G ξ)))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun j => Planar.Recovery.Plane.Embedding.pull (r.mesh j) (input w (a j) ν hk)) atTop (𝓝 (Planar.Recovery.Plane.Embedding.pull r.field (lift hm))) := by
  have hh := h.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (hh.congr fun j => ?_)
  let y := Planar.Recovery.Plane.Embedding.pull (r.mesh j) (input w (a j) ν hk)
  let x := Planar.Recovery.Plane.Embedding.pull r.field (lift hm)
  have h₁ : ⇑y =ᵐ[ρ] fun ξ => (Real.exp (source w (a j) H (π j ξ)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ (r.mesh j)).trans
      ((r.mesh j).quasiMeasurePreserving.ae_eq_comp (input_ae _ _ _ _))
  have h₂ : ⇑x =ᵐ[ρ] fun ξ => (Real.exp (X (G ξ)) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp (lift_ae hm))
  refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (norm_nonneg (y-x)))
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def]
  refine Eq.trans ?_ (integral_re (L2.integrable_inner _ _))
  refine integral_congr_ae ?_
  filter_upwards [h₁,h₂,Lp.coeFn_sub y x] with ξ hy hx hs
  rw [hs,Pi.sub_apply,hy,hx,← Complex.ofReal_sub]
  rw [RCLike.inner_apply,Complex.conj_ofReal,← Complex.ofReal_mul,RCLike.re_eq_complex_re,
    Complex.ofReal_re,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
