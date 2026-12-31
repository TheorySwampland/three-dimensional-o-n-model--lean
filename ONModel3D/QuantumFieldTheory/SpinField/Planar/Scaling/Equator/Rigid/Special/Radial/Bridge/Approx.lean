module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An unmarked outer charge can be tested on local annular
operators alone. The flux is continuous on the physical plane
and its compensating term is continuous for the joint graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Modular.Inclusion (Ground)
open Thermal.Exclusion.Delete.Exterior.Shell renaming velocity → shellVelocity
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth)
open Flux (charge enlarge enlarge_smooth enlarge_compact)
open WallFilter.Plane (Annular Tempered)
open scoped Topology InnerProductSpace ContDiff

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H)
    {U : ℝ → Motion H} {V : Motion H} {x : H}
    {R D r a b c : ℝ}

local notation "η₀" => (Fin.elim0 : Fin 0 → Mark)

variable [CompleteSpace H] {G : Ground H}

def LocalGenerator (G : Ground H) (U : ℝ → Motion H) (V : Motion H) (R D r : ℝ) : Prop :=
  ∀ A, Annular G U V E.l r (16/r) A →
    charge (E.response R η₀ 0 (E.p (R/2) (A G.vacuum))) (shellVelocity 1) (enlarge D) +
      E.mixed R η₀ 0 (E.p (R/2) (WallFilter.Plane.translated U V E.l (R+R/2) (A G.vacuum))) = 0

variable [CompleteSpace P.E]

theorem outer_continuous (hD : 32*E.b < D) (hR : 2^14*D < R)
    {W : Point 2 → Point 2} (hW : Continuous W) :
    Continuous (fun x => charge (E.response R η₀ 0 x) W (enlarge D)) := by
  have hd : 0 < D := by linarith only [E.positive,hD]
  have hs (y : Point 2) (hy : y ∈ tsupport (weight (enlarge D) W)) :
      E.Clear R (Fin.cons y (0 : Config 2 0)) :=
    E.empty_shell (by linarith only [hd,hR]) hD (weight_support _ _ hy)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc := E.action_continuous η₀ x (weight_continuous (enlarge_smooth D) hW)
    (weight_compact (enlarge_compact hd) W) hs
  refine (hc.comp (f := fun z => (0,z)) (continuous_const.prodMk continuous_id).continuousAt)
    |>.congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact (charge_eq _ _ _).symm

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem prepared_path (h : Tempered U V E.l E.J E.p) (hb : 0 < b) (hc : 0 < c) (y : H) :
    ContDiffAt ℝ 1 (WallFilter.Plane.path U V E.l (E.p b (E.J.push (E.p c) y))) 0 := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h.prepared hb hc y
  exact (h.rel.regular ((mem_orbit.mp h₁).differentiable (by simp) 0)
    h₂ ((mem_orbit.mp h₃).differentiable (by simp) 0)).contDiffAt

omit [CompleteSpace H] [CompleteSpace P.E] in
theorem generator_value (h : Tempered U V E.l E.J E.p) (hR : 0 < R)
    (hb : 0 < b) (hc : 0 < c) (y w : H)
    (hw : HasDerivWithinAt (fun t => E.J.push (E.p t)
      (E.p R (E.p (R/2) (E.p b (E.J.push (E.p c) y)))))
      (-(E.p R w)) (Set.Ici 0) 0) :
    w = E.p (R/2) (WallFilter.Plane.translated U V E.l (R+R/2) (E.p b (E.J.push (E.p c) y))) := by
  obtain ⟨hx,hl,_,hq⟩ := h.prepared hb hc y
  have hh := h.generator (a := R+R/2) (by positivity) hx hl hq
  simp only [E.heats.add _ _ hR.le (half_pos hR).le] at hh
  have he := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hw hh
  apply sub_eq_zero.mp
  exact E.heats.heat_injective hR.le (by rw [map_sub,neg_injective he,sub_self])

theorem generator_of_annular (g : WallFilter.Plane.Region G U V E.l)
    (h : Tempered U V E.l E.J E.p) (hD : 32*E.b < D) (hR : 2^14*D < R)
    (hr : 0 < r) (hA : E.LocalGenerator G U V R D r) :
    E.GeneratorLaw R D := by
  intro b hb c hc y w _ hw
  let x := E.p b (E.J.push (E.p c) y)
  have hp : 0 < R := by linarith only [hD,hR,E.positive]
  have he := E.generator_value h hp hb hc y w hw
  obtain ⟨A,ha,ht⟩ := Annular.approx g hr (E.prepared_path h hb hc y)
  have hc₁ := E.outer_continuous hD hR (velocity_smooth 1).continuous
  have h₁ : Tendsto (fun n => charge (E.response R η₀ 0 (E.p (R/2) (A n G.vacuum)))
      (shellVelocity 1) (enlarge D)) atTop
      (𝓝 (charge (E.response R η₀ 0 (E.p (R/2) x)) (shellVelocity 1) (enlarge D))) :=
    ((hc₁.comp (E.p _).continuous).tendsto x).comp ht.fst_nhds
  have h₂ : Tendsto (fun n => WallFilter.Plane.translated U V E.l (R+R/2) (A n G.vacuum)) atTop
      (𝓝 (WallFilter.Plane.translated U V E.l (R+R/2) x)) :=
    ((ht.snd_nhds.snd_nhds.snd_nhds.const_smul (-Complex.I)).add
      (ht.snd_nhds.snd_nhds.fst_nhds.const_smul (2*(R+R/2)))).sub
      ((ht.snd_nhds.fst_nhds.const_smul (-Complex.I)).const_smul ((R+R/2)^2))
  have h₃ := ((E.mixed R η₀ 0).continuous.comp (E.p (R/2)).continuous).continuousAt.tendsto.comp h₂
  rw [he]
  exact tendsto_nhds_unique (h₁.add h₃)
    (tendsto_const_nhds.congr fun n => (hA _ (ha n)).symm)

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
