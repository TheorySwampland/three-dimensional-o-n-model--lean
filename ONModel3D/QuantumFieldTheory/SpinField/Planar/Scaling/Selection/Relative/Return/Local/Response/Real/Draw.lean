module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Draw.Square
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Private letters on disjoint finite tables factor conditionally on
the physical field. All tables and their positions may be different. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Insertion.Radial (Eigen flow UnitRadius)
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "b" => (width m:ℝ)

open ProbabilityTheory
open StatisticalMechanics (move moveIndex mem_move)
open Speed.Depth.Radial.Magnetic.Spin (letter letter_integral letter_measurable letter_norm)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open Meet.Restart.Layer (shiftMap translate_ae shift_preserves)
open scoped ProbabilityTheory

section Sensor

variable (W : Reader A) (x : Fin q → Site) (n : Fin q → ℕ)
    (f : ∀ i, (↥(box (n i)) → A) → ℝ)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box (n i))) (move (x j) (box (n j))))

include hd in
omit [Nonempty A] in
private theorem conditional_product (ω : Field 2) (J : Finset (Fin q)) :
    (∫ σ, ∏ i ∈ J, letter (x i) (f i) σ ∂W.sensor.given ω) =
      ∏ i ∈ J, mean W (n i) (f i) (Meet.Restart.shift (x i) ω) := by
  let _ (j : Site) : IsProbabilityMeasure (finiteLaw (W.sensor.read ω j).mass) :=
    finiteLaw_probability (fun a => ((W.sensor.read ω j).positive a).le) (W.sensor.read ω j).total
  have hi : iIndepFun (fun j (σ : Site → A) => σ j) (W.sensor.given ω) :=
    iIndepFun_infinitePi (P := fun j => finiteLaw (W.sensor.read ω j).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hiJ ih =>
    let S (j) := move (x j) (box (n j))
    let U := J.biUnion S
    let H (σ : Site → A) := ∏ j ∈ J, letter (x j) (f j) σ
    have hU : Disjoint (S i) U := by
      refine disjoint_left.mpr fun a ha hu => ?_
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hu
      exact disjoint_left.mp (hd (show i ≠ j from fun h => hiJ (h ▸ hj))) ha h
    have hH : DependsOn H (U : Set Site) := by
      intro σ σ' h
      refine prod_congr rfl fun j hj => congrArg (f j) (funext fun k => ?_)
      exact h _ (mem_biUnion.mpr ⟨j,hj,(mem_move _ _).mpr k.property⟩)
    obtain ⟨g,hg⟩ := dependsOn_iff_exists_comp.mp hH
    have hind : IndepFun (letter (x i) (f i)) H (W.sensor.given ω) := by
      rw [hg]
      exact (hi.indepFun_finset _ _ hU (fun j => measurable_pi_apply j)).comp
        (measurable_of_finite (fun y : ↥(S i) → A => f i (y ∘ moveIndex (x i) (box (n i)))))
        (measurable_of_finite g)
    have hmeas : Measurable H := Finset.measurable_prod _ fun j _ => letter_measurable _ _
    simp only [prod_insert hiJ]
    exact (hind.integral_fun_mul_eq_mul_integral
      (letter_measurable _ _).aestronglyMeasurable hmeas.aestronglyMeasurable).trans
      (congrArg₂ (· * ·) (letter_integral _ _ _ _) ih)

include hd in
omit [Nonempty A] in
private theorem draw_product (P : FieldLaw 2) :
    (∫ σ, ∏ i, letter (x i) (f i) σ ∂(W.sensor.draw P).toMeasure) =
      ∫ ω, ∏ i, mean W (n i) (f i) (Meet.Restart.shift (x i) ω) ∂P.toMeasure := by
  let κ : Kernel (Field 2) (Site → A) := ⟨W.sensor.given,W.sensor.measurable_given⟩
  let _ : IsMarkovKernel κ := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (W.sensor.given ω))⟩
  let ρ := P.toMeasure ⊗ₘ κ
  have hs : ρ.map Prod.snd = (W.sensor.draw P).toMeasure := by
    rw [show ρ.map Prod.snd = ρ.snd from rfl,Measure.snd_compProd]
    rfl
  let F (σ : Site → A) := ∏ i, letter (x i) (f i) σ
  have hm : Measurable F := Finset.measurable_prod _ fun _ _ => letter_measurable _ _
  have hF : Integrable (fun z => F z.2) ρ := by
    refine Integrable.of_bound (hm.comp measurable_snd).aestronglyMeasurable
      (∏ i, ‖f i‖) (.of_forall fun z => ?_)
    dsimp only [F]
    rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => letter_norm _ _ _
  change (∫ σ, F σ ∂(W.sensor.draw P).toMeasure) = _
  rw [← hs,integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,Measure.integral_compProd hF]
  exact integral_congr_ae (.of_forall fun ω => conditional_product W x n f hd ω univ)

end Sensor

namespace CubicTest

variable {z : space Q Δ} (u : CubicTest v T z)

def field (x : Point 2) : Radial.interior Q x (Model.ball u.n) :=
  (offset v.system (v.cylinder u.f) x).choose

theorem field_repr (x : Point 2) :
    (u.field x).val =ᵐ[μ] mean v.W u.n u.f ∘ Annulus.move x :=
  (offset v.system (v.cylinder u.f) x).choose_spec.1

theorem field_read (x : Point 2) :
    Radial.inward v.system x (Model.ball u.n) (u.field x) = (v.cylinder u.f).read v.system :=
  (offset v.system (v.cylinder u.f) x).choose_spec.2

theorem letter_ae (x : Site) :
    ⇑(shiftMap v.fixed v.homogeneous x u.letter).val =ᵐ[v.q.toMeasure] Speed.Depth.Radial.Magnetic.Spin.letter x u.f :=
  (translate_ae v.homogeneous x u.letter.val).trans
    ((shift_preserves v.homogeneous x).quasiMeasurePreserving.ae_eq_comp
      (Meet.Terminal.evaluate_word v.q (box u.n) u.f))

end CubicTest

theorem cylinder_draw {z : Fin q → space Q Δ} (u : ∀ i, CubicTest v T (z i)) (x : Fin q → Site)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box (u i).n)) (move (x j) (box (u j).n))) :
    letterIntegral v (fun i => (u i).letter) x =
      ∫ ω, ∏ i, ((u i).field (embed (x i))).val ω ∂μ := by
  have h := draw_product v.W x (fun i => (u i).n) (fun i => (u i).f) hd (normalizedLaw Q)
  rw [v.actual.draw] at h
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · filter_upwards [ae_all_iff.mpr fun i => (u i).letter_ae (x i)] with σ hσ
    exact prod_congr rfl fun i _ => hσ i
  filter_upwards [ae_all_iff.mpr fun i => (u i).field_repr (embed (x i))] with ω hω
  exact prod_congr rfl fun i _ => (hω i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
