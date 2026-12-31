module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Conjugate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The ordinary time charge is continuous on the entire testing
plane. Its local identity therefore extends by ordinary density
after shifting the time derivative to the other heat factor. -/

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

def LocalTime (G : Ground H) (U : ℝ → Motion H) (V : Motion H) (R D r : ℝ) : Prop :=
  ∀ A, Annular G U V E.l r (16/r) A →
    charge (E.response R η₀ 0 (E.p (R/2) (A G.vacuum)))
      (fun _ => QFTInfra.CFT.axis 2) (enlarge D) =
      E.mixed R η₀ 0 (E.p (R/2) (energy U (A G.vacuum)))

private theorem dense_heat (ha : 0 ≤ a) : DenseRange (E.p a) := by
  refine (backward_dense E.heats 0).mono ?_
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v a,by simpa only [sub_zero] using hv 0 a ha⟩

theorem annular_dense (g : WallFilter.Plane.Region G U V E.l) (h : Tempered U V E.l E.J E.p)
    (hr : 0 < r) (ha : 0 ≤ a) :
    Dense {x | ∃ A, Annular G U V E.l r (16/r) A ∧ E.p a (A G.vacuum) = x} := by
  have hp := E.dense_heat zero_le_one
  have hq : DenseRange (E.J.push (E.p 1)) := by
    have he : ⇑(E.J.push (E.p 1)) = V ∘ (E.p 1) ∘ V :=
      funext (h.reverse 1 zero_le_one)
    rw [he]
    exact V.surjective.denseRange.comp
      (hp.comp V.surjective.denseRange (E.p 1).continuous) V.continuous
  have hd := (E.dense_heat ha).comp (hp.comp hq (E.p 1).continuous) (E.p a).continuous
  intro x
  rw [← closure_closure]
  refine closure_mono ?_ (hd x)
  rintro _ ⟨y,rfl⟩
  obtain ⟨A,hA,ht⟩ := Annular.approx g hr (E.prepared_path h one_pos one_pos y)
  exact mem_closure_of_tendsto (((E.p a).continuous.tendsto _).comp ht.fst_nhds)
    (.of_forall fun n => ⟨A n,hA n,rfl⟩)

variable [CompleteSpace P.E]

theorem time_of_annular (g : WallFilter.Plane.Region G U V E.l) (h : Tempered U V E.l E.J E.p)
    (hD : 32*E.b < D) (hR : 2^14*D < R) (hr : 0 < r)
    (hA : E.LocalTime G U V R D r) (z : H) :
    HasDerivAt (fun t => E.mixed (R/2) η₀ 0 (E.p (R/2-t) z))
      (charge (E.response R η₀ 0 z) (fun _ => QFTInfra.CFT.axis 2) (enlarge D)) 0 := by
  have hp : 0 < R/2 := by linarith only [E.positive,hD,hR]
  have ht : 256*E.b < R/2 := by linarith only [E.positive,hD,hR]
  obtain ⟨y,hy,hy'⟩ := E.planes.reads E.positive E.ratio E.setup.positive E.setup.priced
    (show 32*E.b ≤ R/2 by linarith only [E.positive,ht])
  have hyR := hy' R (by linarith)
  rw [show R-R/2 = R/2 by ring] at hyR
  let Y := E.p (R/2) y
  let F := fun x => charge (E.response R η₀ 0 x) (fun _ => QFTInfra.CFT.axis 2) (enlarge D)
  let B := fun x => (⟪energy U Y,x⟫_ℂ).re
  have he : F = B := by
    have hF : Continuous F := E.outer_continuous hD hR continuous_const
    have hB : Continuous B := Complex.continuous_re.comp (continuous_const.inner continuous_id)
    refine Continuous.ext_on (E.annular_dense g h hr hp.le) hF hB ?_
    rintro _ ⟨A,ha,rfl⟩
    have hΩ : G.vacuum ∈ orbit U := by
      rw [mem_orbit,funext g.fixed]
      exact contDiff_const
    have hx := smooth_orbit (ha.direct g) hΩ
    unfold F B
    rw [hA A ha,E.empty (by linarith only [ht,hp]) η₀ 0 hyR,
      ← h.clock.commute _ hp _ hx,
      energy_symmetric g.group.zero (h.clock.regular _ hp y) (h.clock.regular _ hp _)]
  change HasDerivAt _ (F z) 0
  rw [he]
  have hs : HasDerivAt (fun t : ℝ => R/2-t) (-1) 0 := (hasDerivAt_id' _).const_sub _
  have hd := (Passage.heat_derivative h.clock hp y).scomp_of_eq 0 hs (sub_zero _).symm
  rw [neg_one_smul,neg_neg] at hd
  have hi := hd.inner ℂ (hasDerivAt_const (0:ℝ) z)
  rw [inner_zero_right,zero_add] at hi
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi).congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hp] with t ht'
  rw [E.empty ht η₀ 0 hy,E.heats.symmetric _ (sub_nonneg.mpr (le_of_lt ht'))]
  rfl

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
