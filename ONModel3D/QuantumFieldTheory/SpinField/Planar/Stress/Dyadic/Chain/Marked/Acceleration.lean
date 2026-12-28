module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Scaled

/-!
# Acceleration of a table presented by its magnetic profiles

Agreement of first derivatives is needed only on the six axes.
Linearity then identifies the derivative indexed by their bracket.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Marked

open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology

open Variation

private def functional (p : Probe) : Motion →ₗ[ℝ] ℝ where
  toFun := value p
  map_add' := by
    intros
    simp only [value, Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  map_smul' := by
    intros
    simp only [value, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

private theorem functional_sum (x : Point 2) (V : Label → ℝ) (X : Motion) :
    (∑ b, value (globalProbe x b) X * V b) =
      ∑ a, value X (probe a) * ∑ b, value (globalProbe x b) (probe a) * V b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : value (globalProbe x b) X =
      ∑ a, value X (probe a) * value (globalProbe x b) (probe a) :=
    expansion (functional (globalProbe x b)) X
  rw [he, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

def axis (P : Plan) (C : Channel) (b : Label) : Observable :=
  cost (P.ratio C) b •
    P.window.channel P.law P.cutoff P.k C.length C.frame C.height (P.center C) (some b) C.color

theorem first_expansion (P : Plan) (C : Channel) (a : Label) (σ : SpinConfiguration 2) :
    P.first C a σ = ∑ b, value (globalProbe C.pos b) (probe a) * axis P C b σ := by
  change Variation.sample P.law P.cutoff P.k C.length C.height (P.center C) C.color
    (scaledFirst P.window P.k C.frame C.pos (P.ratio C) a) σ = _
  rw [scaledFirst_basis, map_sum, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, mul_smul, ContinuousMap.smul_apply]
  rfl

theorem second_expansion (P : Plan) (C : Channel) (a b : Label) (σ : SpinConfiguration 2) :
    P.second C b a σ - P.second C a b σ =
      ∑ c, value (bracket (probe a) (probe b)) (probe c) * P.first C c σ := by
  let Z := Variation.sample P.law P.cutoff P.k C.length C.height (P.center C) C.color
  let F := scaledSecond P.window P.k C.frame C.pos (P.ratio C)
  change (Z (F b a) - Z (F a b)) σ = _
  simp only [first_expansion]
  rw [← functional_sum C.pos (fun c => axis P C c σ), ← map_sub, scaledSecond_bracket,
    map_sum, ContinuousMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, mul_smul, ContinuousMap.smul_apply]
  rfl

variable {I : Type} {S : Layout I} {P : Plan} {T : Grid.Table I}

structure Reads (S : Layout I) (P : Plan) (T : Grid.Table I) : Prop where
  data : WindowData T.pos T.signal T.velocity
  signal : ∀ u, (P.tuned (S.template u)).signal (S.entry u) = T.signal u
  first : ∀ u a, (P.tuned (S.template u)).first (S.entry u) a = Flow.full data a u

namespace Reads

variable (h : Reads S P T)

def acceleration : Acceleration h.data where
  change i a b c := ⟨(P.tuned (S.template (i,c))).second (S.entry (i,c)) a b,
    Plan.continuous_second _ _ _ _⟩
  commute i a b c := by
    ext σ
    simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, second_expansion,
      h.first, Flow.full, WindowData.drive_apply]
    exact (functional_sum (T.pos i) (fun d => T.velocity i d c σ)
      (bracket (probe a) (probe b))).symm

theorem realizes : S.Realizes P h.acceleration :=
  ⟨h.signal, h.first, fun _ _ _ => rfl⟩

end Reads

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
