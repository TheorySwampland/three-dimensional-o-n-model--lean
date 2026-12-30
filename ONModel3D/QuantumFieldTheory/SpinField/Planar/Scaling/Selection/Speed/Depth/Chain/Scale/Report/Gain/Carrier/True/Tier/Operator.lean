module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Prediction
import Mathlib.Tactic.Positivity

/-! The cube and color action on a full letter space. It carries the
orthogonal projection away from one site to the corresponding projection
away from its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Filter MeasureTheory Reference
open Meet.Restart
open Meet.Reading (Hilbert event measurable_event)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 site site_add site_box digit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (condition residual)
open Submodule (eq_starProjection_of_mem_orthogonal le_orthogonal_orthogonal)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p : Letters A} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}

/-- Natural action of the common group on the block rule. -/
def Respects (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) : Prop :=
  ∀ a : Group3, ∀ x i b, (K.rule (K.input (Layer.relabel (site a.1) (β a) x) i)).mass ((β a).symm b) =
    (K.rule (K.input x (site a.1 i))).mass b

def Symmetric.action (h : Symmetric β p) (hK : Respects β K) : Layer.Cubic Group3 K p where
  site := site.comp (MonoidHom.fst _ _)
  letter := β
  add a := site_add a.1
  cube a := site_box a.1
  law := h
  rule := hK

section
variable (U : Layer.Cubic Group3 K p)

theorem operator_inner (a : Group3) (f g : Hilbert p) :
    ⟪U.operator a f,U.operator a g⟫ = ⟪f,g⟫ :=
  LinearIsometry.inner_map_map (Lp.compMeasurePreservingₗᵢ ℝ (U.act a) (U.preserves a)) f g

theorem operator_residual (a : Group3) {i : Site} {f : Hilbert p} (hf : f ∈ residual p i) :
    U.operator a f ∈ residual p (U.site a i) := by
  intro S hi x
  let u := U.site a⁻¹
  let v := U.letter a⁻¹
  let T := S.map u.toEmbedding
  let y := v ∘ x ∘ (S.equivMap u.toEmbedding).symm
  have ht : i ∉ T := by
    intro hit
    obtain ⟨j,hj,he⟩ := mem_map.mp hit
    have he' : U.site a⁻¹ j = i := he
    rw [map_inv] at he'
    exact hi ((show j = U.site a i from (U.site a).symm_apply_eq.mp he') ▸ hj)
  have hm := U.preserves a⁻¹
  have hs := setIntegral_map (μ := p.toMeasure) (measurable_event S x)
    (f := ⇑(U.operator a f)) (by rw [hm.map_eq]; exact (Lp.memLp _).aestronglyMeasurable)
    hm.measurable.aemeasurable
  have he : U.act a⁻¹ ⁻¹' event S x = event T y := Tagged.Omit.relabel_preimage u v S x
  rw [hm.map_eq,he] at hs
  refine Eq.trans (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) _) ?_
  refine hs.trans ((integral_congr_ae (ae_restrict_of_ae ?_)).trans
    ((L2.inner_indicatorConstLp_one (measurable_event T y) (measure_ne_top _ _) f).symm.trans (hf T ht y)))
  refine (hm.quasiMeasurePreserving.ae_eq_comp (U.operator_ae a f)).trans ?_
  exact .of_forall fun w => congrArg f (U.act_inv a w)

set_option synthInstance.maxHeartbeats 80000 in
theorem operator_condition (a : Group3) (i : Site) (f : Hilbert p) :
    condition p (U.site a i) (U.operator a f) = U.operator a (condition p i f) := by
  refine eq_starProjection_of_mem_orthogonal ?_ ?_
  · intro g hg
    have h := operator_residual U a⁻¹ hg
    rw [map_inv,show (U.site a)⁻¹ (U.site a i) = i from (U.site a).symm_apply_apply i] at h
    rw [← operator_inner U a⁻¹,← U.operator_mul,inv_mul_cancel,U.operator_one]
    exact (residual p i)ᗮ.starProjection_apply_mem f _ h
  rw [← map_sub]
  refine le_orthogonal_orthogonal _ (operator_residual U a ?_)
  intro S hi x
  rw [inner_sub_right,LocalTest.condition_inner hi,sub_self]

theorem operator_difference (a : Group3) (i : Site) (f : Hilbert p) :
    Layer.difference p (U.site a i) (U.operator a f) = U.operator a (Layer.difference p i f) := by
  change U.operator a f - condition p (U.site a i) (U.operator a f) = U.operator a (f - condition p i f)
  rw [operator_condition,map_sub]

end

variable (h : Symmetric β p) (hK : Respects β K)

omit [MeasurableSingletonClass A] in
theorem Symmetric.pattern (a : Group3) (r : ℕ) (y : Word A r) :
    (h.action hK).pattern a⁻¹ r y = Spin.carryWord β a r y := by
  funext i
  change (β a⁻¹).symm (y ((h.action hK).index a⁻¹ r i)) = β a (y ((digit a.1 r).symm i))
  rw [map_inv]
  refine congrArg (fun j => β a (y j)) (Subtype.ext ?_)
  change site a.1⁻¹ i.val = (site a.1).symm i.val
  rw [map_inv]
  rfl

theorem Symmetric.expand (a : Group3) (f : ∀ r, Word A r → ℝ) (r : ℕ) :
    (h.action hK).operator a⁻¹ ((Hilbert.tests p).expand (box r) (f r)) =
      (Hilbert.tests p).expand (box r) (rotate β a f r) := by
  rw [Layer.Cubic.operator_expand]
  exact congrArg _ (funext fun y => congrArg (f r) (h.pattern hK a r y))

/-- Averaging on the Hilbert space parallel to the word average. -/
def Symmetric.projection : Hilbert p →L[ℝ] Hilbert p :=
  (Fintype.card Group3:ℝ)⁻¹ • ∑ a : Group3, (h.action hK).operator a⁻¹

theorem Symmetric.project (V : Hilbert p) :
    h.projection hK V = (Fintype.card Group3:ℝ)⁻¹ • ∑ a : Group3, (h.action hK).operator a⁻¹ V := by
  rw [Symmetric.projection,_root_.smul_apply,_root_.sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
