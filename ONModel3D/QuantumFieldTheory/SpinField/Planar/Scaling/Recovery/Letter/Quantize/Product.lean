module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Plan
public import Mathlib.MeasureTheory.Integral.Pi

/-! The joint cell mass factors into true single-tile letter
probabilities whenever each signal row uses its own tile height.
This includes the two magnetic coordinates at every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Plan

open MeasureTheory ProbabilityTheory StatisticalMechanics.FixedCenter.Five
open UniqueCFT.Geometry.Sector.Level.Mesh

variable {E H I B : Type} [MeasurableSpace E] [MeasurableSpace H]
    {π : Measure E} [IsProbabilityMeasure π] (P : Plan H π)
    [Fintype I] [Fintype B] {m : ℕ}

def scalar (i : Index m) (x : ℝ) :=
  ∫ z in Grid.index m ⁻¹' {i}, gaussianPDFReal x 1 z

def chance (w : I → Index m) (x : I → ℝ) := ∏ i, scalar (w i) (x i)

theorem gaussian (w : I → Index m) (x : I → ℝ) :
    (∫ z in Grid.read m ⁻¹' {w}, Heat.pdf 1 x z) = chance w x := by
  have he : Grid.read m ⁻¹' {w} = Set.univ.pi (fun i => Grid.index m ⁻¹' {w i}) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_univ_pi,funext_iff,
      Grid.read,Function.comp_apply]
  rw [he,volume_pi,Measure.restrict_pi_pi]
  simp only [Heat.pdf,one_pow,Real.toNNReal_one]
  exact integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (x i) 1)

theorem mass_eq {F : E → I → ℝ} (hF : Measurable F) (h : H) (w : I → Index P.m) :
    (P.partition I).mass F (h,w) =
      ∫ e in P.height ⁻¹' {h}, chance w (F e) ∂π := by
  have he : (P.partition I).word ⁻¹' {(h,w)} =
      (P.height ⁻¹' {h}) ×ˢ (Grid.read P.m ⁻¹' {w}) := by
    ext p
    simp only [partition,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_prod,Prod.mk.injEq]
  have hi : Integrable (weight F) ((π.restrict (P.height ⁻¹' {h})).prod
      (volume.restrict (Grid.read P.m ⁻¹' {w}))) := by
    rw [Measure.prod_restrict]
    exact (integrable_weight π hF).integrableOn
  rw [Partition.mass,he,← Measure.prod_restrict,integral_prod _ hi]
  exact integral_congr_ae (.of_forall fun e => gaussian w (F e))

def rows (F : B → E → I × Fin 2 → ℝ) (e : B → E) (u : (B × I) × Fin 2) :=
  F u.1.1 (e u.1.1) (u.1.2,u.2)

omit [Fintype I] [Fintype B] in
theorem measurable_rows {F : B → E → I × Fin 2 → ℝ} (hF : ∀ b, Measurable (F b)) :
    Measurable (rows F) :=
  Measurable.of_eval fun u => ((measurable_pi_apply _).comp (hF u.1.1)).comp
    (measurable_pi_apply _)

def block (w : (B × I) × Fin 2 → Index m) (b : B) (u : I × Fin 2) :=
  w ((b,u.1),u.2)

omit [MeasurableSpace E] in
theorem chance_rows (F : B → E → I × Fin 2 → ℝ) (e : B → E)
    (w : (B × I) × Fin 2 → Index m) :
    chance w (rows F e) = ∏ b, chance (block w b) (F b (e b)) := by
  simp only [chance,Fintype.prod_prod_type,rows,block]

theorem mass_rows {F : B → E → I × Fin 2 → ℝ} (hF : ∀ b, Measurable (F b))
    (h : B → H) (w : (B × I) × Fin 2 → Index P.m) :
    ((P.power B).partition ((B × I) × Fin 2)).mass (rows F) (h,w) =
      ∏ b, (P.partition (I × Fin 2)).mass (F b) (h b,block w b) := by
  have he : (P.power B).height ⁻¹' {h} =
      Set.univ.pi (fun b => P.height ⁻¹' {h b}) := by
    ext e
    simp only [power,Set.mem_preimage,Set.mem_singleton_iff,Set.mem_univ_pi,funext_iff,
      Function.comp_apply]
  refine ((P.power B).mass_eq (measurable_rows hF) h w).trans ?_
  rw [he,Measure.restrict_pi_pi]
  change (∫ e, chance (m := P.m) w (rows F e)
    ∂Measure.pi (fun b => π.restrict (P.height ⁻¹' {h b}))) = _
  simp_rw [chance_rows]
  rw [integral_fintype_prod_eq_prod (fun b e => chance (block w b) (F b e))]
  exact Finset.prod_congr rfl fun b _ => (P.mass_eq (hF b) _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Plan
end
