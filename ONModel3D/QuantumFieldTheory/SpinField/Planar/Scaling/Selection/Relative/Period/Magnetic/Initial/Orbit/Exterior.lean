module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Orbit.Alphabet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.View

/-! Transform a compact exterior moment by the same signed
permutation as the internal diagram. The test weights on the field
side are transferred by the adjoint of composition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit

open MeasureTheory Network Network.Flow Finset Critical
open Slot (Mass Local point)
open Recovery.Letter.Restart.Symmetry (Signed)
open Mark.Orbit (push pull turn polarity)
open Packing (Points)
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (inner_toLp memLp_product)
open scoped InnerProductSpace Classical

variable {κ : Type} {F : Network.Flow.Frame κ} {u q d : ℝ}
    {η : Wide} {g : Layout F u q} {μ : FieldLaw 2}
    {Z : Field 2 → ℝ} {L : Table.Map (Local F u)} {k : ℕ} (s : Signed (Fin 2))

theorem move (hZ : MemLp Z 2 μ.toMeasure) :
    ∃ W : Field 2 → ℝ, MemLp W 2 (μ.map (field s)).toMeasure ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 (μ.map (field s)).toMeasure →
        (∫ ω, f ω * W ω ∂(μ.map (field s)).toMeasure) =
          ∫ ω, f (field s ω) * Z ω ∂μ.toMeasure := by
  let ν := μ.map (field s)
  have hv : MeasurePreserving (field s) μ.toMeasure ν.toMeasure :=
    ⟨measurable_field s,rfl⟩
  let V : Space ν →L[ℝ] Space μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ (field s) hv).toContinuousLinearMap
  let W := V.adjoint (hZ.toLp Z)
  refine ⟨W,Lp.memLp W,fun f hf => ?_⟩
  have he : (∫ ω, f ω * W ω ∂ν.toMeasure) = ⟪hf.toLp f,W⟫_ℝ := by
    rw [real_inner_comm,inner_toLp]
    exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  rw [he]
  unfold W
  rw [ContinuousLinearMap.adjoint_inner_right,inner_toLp]
  have hc : V (hf.toLp f) =ᵐ[μ.toMeasure] f ∘ field s :=
    (Lp.coeFn_compMeasurePreserving (hf.toLp f) hv).trans
      (hv.quasiMeasurePreserving.ae hf.coeFn_toLp)
  refine integral_congr_ae ?_
  filter_upwards [hc] with ω h
  exact congrArg (· * Z ω) h

theorem reading (g : Layout F u q) (η : Wide) (d : ℝ) (L : Table.Map (Local F u))
    (c : Fin k → Fin 2) (f : Fin 2 → RealTest) (x : Points k) :
    g.reading η (fun j => ⇑(f j)) d (pull s L) c x =
      (∏ i, s.sign (c i)) *
        g.reading η (fun j => ⇑(f (s.perm.symm j))) d L (s.perm ∘ c) x := by
  by_cases hx : Good q x
  · have ht : turn s (g.diagram c x) = g.diagram (s.perm ∘ c) x := by
      apply Subtype.ext
      change Mark.Orbit.permute s (g.diagram c x).val = _
      rw [g.diagram_val _ hx,g.diagram_val _ hx]
      rfl
    have hp : polarity s (g.diagram c x).val = ∏ i, s.sign (c i) := by
      rw [g.diagram_val _ hx]
      rfl
    rw [Layout.reading,Layout.reading,ite_eq_left hx,ite_eq_left hx,
      ← Mark.Orbit.eval_push,Mark.Orbit.push_point,hp,ht,map_smul,_root_.smul_apply,smul_eq_mul]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    exact mul_left_comm ..
  simp [Layout.reading,hx]

theorem exterior (h : Exterior g η d μ L Z) :
    ∃ W, Exterior g η d (μ.map (field s)) (pull s L) W ∧
      ∀ f : Field 2 → ℝ, MemLp f 2 (μ.map (field s)).toMeasure →
        (∫ ω, f ω * W ω ∂(μ.map (field s)).toMeasure) =
          ∫ ω, f (field s ω) * Z ω ∂μ.toMeasure := by
  obtain ⟨W,hW,he⟩ := move s h.moment
  have hm := regular s h.regular
  refine ⟨W,Exterior.of_pair hm hW ?_,he⟩
  intro k c f hf
  let t (i) := componentTest (N := 2) (c i) (f (c i))
  rw [he _ (memLp_product hm.products t)]
  simp_rw [reading s g η d L c f]
  rw [integral_const_mul,h.pair _ _ (fun j => f (s.perm.symm j)) (fun _ => hf _),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only [Function.comp_apply,t]
  simp only [Equiv.symm_apply_apply]
  have hv (i) := component s ω (c i) (f (c i))
  simp_rw [hv]
  rw [prod_mul_distrib,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Orbit
end
