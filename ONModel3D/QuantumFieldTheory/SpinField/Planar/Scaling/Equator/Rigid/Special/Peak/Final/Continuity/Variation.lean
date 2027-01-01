module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Continuity.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Response

/-! Continuous data for the unperturbed and differentiated
observables on a fixed lattice. Both use the same perturbation
of the logarithmic length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity

open Critical NonGaussian Set MeasureTheory Real Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile (amp codim gain)
open Source.Insertion (driveTest drive leg bulk charge point_bounded
  continuous_codim continuous_drift gain_hasDerivAt_exp)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {A : Type*} [TopologicalSpace A] {F : Frame}
    {f L B : A → Point 2 → ℝ} {W : Point 2 → ℝ}

theorem source (hν : IsFreeBoundaryState betaChi F.ν) (hW : Continuous W)
    (hk : HasCompactSupport W) (hL : Continuous (Function.uncurry L)) :
    Supported (fun a => F.source W (L a)) := by
  have hg : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun r => (gain_hasDerivAt_exp hν _ r).continuousAt
  refine ⟨(hW.comp continuous_snd).mul (hg.comp hL),tsupport W,hk,fun a x hx => ?_⟩
  rw [Frame.source,image_eq_zero_of_notMem_tsupport hx,zero_mul]

theorem variation (hν : IsFreeBoundaryState betaChi F.ν) (h : Supported f)
    (hL : Continuous (Function.uncurry L)) (hB : Continuous (Function.uncurry B)) :
    Supported (fun a => driveTest F (f a) (L a) (B a)) := by
  have hc := (continuous_codim hν).comp (continuous_const.add hL : Continuous
    (fun x : A × Point 2 => F.t + L x.1 x.2))
  obtain ⟨K,hK,hk⟩ := h.compact
  exact ⟨(hc.neg.mul h.joint).mul hB,K,hK,fun a x hx => by
    rw [driveTest,Pi.mul_apply,drive,hk a x hx,mul_zero,zero_mul]⟩

theorem correction (hν : IsFreeBoundaryState betaChi F.ν)
    (hL : Continuous (Function.uncurry L)) (u : ℝ) (z : Site) :
    Continuous (fun a => F.correction u z (L a)) := by
  have hc : Continuous (fun a => F.t + L a (F.position z)) :=
    continuous_const.add (hL.comp (continuous_id.prodMk continuous_const))
  exact continuous_const.sub (continuous_const.sub ((continuous_codim hν).comp hc))

theorem fee (hν : IsFreeBoundaryState betaChi F.ν) (h : Supported f)
    (hL : Continuous (Function.uncurry L)) (u : ℝ) (z : Site) :
    Continuous (fun a => charge F u z (f a) (L a)) := by
  have hc : Continuous (fun a => F.t + L a (F.position z)) :=
    continuous_const.add (hL.comp (continuous_id.prodMk continuous_const))
  have he := h.eval (F.position z)
  exact (((continuous_drift hν).comp hc).mul he).add
    ((correction hν hL u z).mul (((continuous_codim hν).comp hc).neg.mul he))

variable [CompactSpace A] [FirstCountableTopology A]

theorem plain (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (h : Supported f) (u : ℝ) (z : Site) :
    Bounded (fun a => bulk F u z (f a)) :=
  (Bounded.constant (hA.translate z)).mul (((h.removed F u z).field hρ).neg.exp)

theorem insert (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (h : Supported f) (hL : Continuous (Function.uncurry L))
    (u : ℝ) (z : Site) :
    Bounded (fun a => F.insert u z (f a) (L a)) :=
  (plain hρ hA h u z).sub ((Bounded.constant (point_bounded hρ (F.position z))).smul
    ((correction hν hL u z).mul (h.eval _)))

theorem differentiated (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (h : Supported f) (hL : Continuous (Function.uncurry L))
    (hB : Continuous (Function.uncurry B)) (u : ℝ) (z : Site) :
    Bounded (fun a => leg F u z (f a) (L a) (B a)) := by
  have hb : Continuous (fun a => B a (F.position z)) :=
    hB.comp (continuous_id.prodMk continuous_const)
  exact ((plain hρ hA h u z).mul (((variation hν h hL hB).removed F u z).field hρ)).neg.sub
    ((Bounded.constant (point_bounded hρ (F.position z))).smul ((fee hν h hL u z).mul hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Continuity
end
