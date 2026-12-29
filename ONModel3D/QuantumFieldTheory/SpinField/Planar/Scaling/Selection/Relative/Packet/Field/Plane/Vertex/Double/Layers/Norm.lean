module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Lateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Piece

/-! The conditional letter lift contracts the finite moments.
The layer expansion can then be centered on the true zero plane
without changing any of its moment costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Filter MeasureTheory QFTInfra.Foundation Reference Meet.Reading
open Equator.Rigid (normalizedLaw)
open LocalTest (regular regular_moment localize_moment)
open Annulus (move move_preserving)
open Annulus.Symmetry.Physical.Translation (shift)
open scoped ENNReal Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem lift_moment {F : Hilbert v.q} {p : ℕ} (hp : 1 ≤ p) (hF : MemLp F p v.q.toMeasure) :
    MemLp (lift v F) p μ ∧ lpNorm (lift v F) p μ ≤ lpNorm F p v.q.toMeasure := by
  have hstage (n : ℕ) : eLpNorm (Lift.stage v n F) p μ ≤ eLpNorm F p v.q.toMeasure := by
    let f := fun x => (Orbit.source v.fixed).average (box n) x F
    have hf := localize_moment v.fixed (box n) F p hp
    have hm : MemLp ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure := by
      rw [← Sample.projection,← Sample.localize_apply]
      exact hf.trans_lt hF.eLpNorm_lt_top
    have he : ⇑(Lift.stage v n F) =ᵐ[μ] mean v.W n f :=
      (v.cylinder f).represents v.system
    calc
      _ = eLpNorm (mean v.W n f) p μ := eLpNorm_congr_ae he
      _ = ENNReal.ofReal (lpNorm (mean v.W n f) p μ) :=
        (ofReal_lpNorm (mean_mem v.W n f (normalizedLaw Q) p)).symm
      _ ≤ ENNReal.ofReal (lpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure) :=
        ENNReal.ofReal_le_ofReal (mean_norm v.actual.draw (zero_lt_one.trans_le hp) n f)
      _ = eLpNorm ((Hilbert.tests v.q).expand (box n) f) p v.q.toMeasure := ofReal_lpNorm hm
      _ ≤ _ := by rw [← Sample.projection,← Sample.localize_apply]; exact hf
  have hlim := eLpNorm_le_of_tendstoInMeasure (.of_forall hstage)
    (tendstoInMeasure_of_tendsto_Lp (lift_limit v F))
    (fun n => (Lp.memLp (Lift.stage v n F)).aestronglyMeasurable)
  exact ⟨hlim.trans_lt hF.eLpNorm_lt_top,ENNReal.toReal_mono hF.ne hlim⟩

def midshift : Point 2 := Pi.single 0 (-(1/2:ℝ))

def centeredLayer (F : regular v.fixed) (L n : ℕ) : Radial.Ambient Q :=
  shift v.system midshift (lift v (layer v F L n 0 + reflectedLayer v F L n 0).val)

theorem centeredLayer_sum {F : regular v.fixed} (hF : F ∈ v.U.Sym v.fixed) (L : ℕ) :
    HasSum (centeredLayer v F L) (shift v.system midshift (lift v (error v F L 0).val)) := by
  have he := (layer_sum v F L 0).add (reflected_sum v hF L 0)
  exact ((shift v.system midshift).toContinuousLinearMap.comp (lift v)).hasSum he

theorem centeredLayer_moment (F : regular v.fixed) (L n p : ℕ) (hp : 1 ≤ p) :
    MemLp (centeredLayer v F L n) p μ ∧
      lpNorm (centeredLayer v F L n) p μ ≤ (2*(n:ℝ))*lpNorm (piece F n).val p v.q.toMeasure := by
  let B := layer v F L n 0
  let C := reflectedLayer v F L n 0
  have h := lift_moment v hp (regular_moment (B+C) p)
  have hpull := move_preserving v.system.normalized midshift
  have he := Lp.coeFn_compMeasurePreserving (lift v (B+C).val) hpull
  have hnorm : lpNorm (centeredLayer v F L n) p μ = lpNorm (lift v (B+C).val) p μ := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact congrArg ENNReal.toReal ((eLpNorm_congr_ae he).trans
      (eLpNorm_comp_measurePreserving h.1.aestronglyMeasurable hpull))
  refine ⟨(h.1.comp_measurePreserving hpull).ae_eq he.symm,?_⟩
  rw [hnorm]
  refine h.2.trans ?_
  rw [Submodule.coe_add,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add _ _),toReal_eLpNorm]
  have hpe : (1:ℝ≥0∞) ≤ (p:ℝ≥0∞) := by exact_mod_cast hp
  refine (lpNorm_add_le (g := ⇑C.val) (regular_moment B p) hpe).trans ?_
  rw [two_mul,add_mul]
  exact add_le_add (layer_norm v F L n 0 p hp) (reflected_norm v F L n 0 p hp)

theorem centeredLayer_summable (F : regular v.fixed) (L k p : ℕ) (hp : 1 ≤ p) :
    Summable (fun n => Orbit.weight k n * lpNorm (centeredLayer v F L n) p μ) := by
  let P := max p 2
  have hP : 2 ≤ P := le_max_right _ _
  have h := (Orbit.Moment.series v.fixed F (k+1) P hP).mul_left 2
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by unfold Orbit.weight; positivity) lpNorm_nonneg) ?_ h
  intro n
  have ht : lpNorm (piece F n).val p v.q.toMeasure ≤ lpNorm (piece F n).val P v.q.toMeasure := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono (regular_moment (piece F n) P).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast le_max_left p 2))
  have hk : 0 ≤ Orbit.weight k n := by unfold Orbit.weight; positivity
  have hn : (n:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_right zero_le_one
  have hu := (centeredLayer_moment v F L n p hp).2.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hn zero_le_two) ht lpNorm_nonneg (by positivity))
  refine (mul_le_mul_of_nonneg_left hu hk).trans_eq ?_
  unfold piece Orbit.weight
  push_cast
  rw [pow_succ]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
