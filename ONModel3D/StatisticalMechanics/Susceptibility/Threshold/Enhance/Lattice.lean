module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Finite
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Improve
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Product
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Passage to the true free state. A translated set of edges is embedded
in each exhaustion volume using the original labels. Thus every translate
uses the same arrow multiplicities, price and exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open Filter PhaseDiagram PhaseDiagram.XY Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat (mark)
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open Separation (region projection contained proj_mem bond Counts)
open Arm (relabel relabel_evaluation)
open scoped Topology

variable {β δ : ℝ} (L : Finset LatticeBond) (x : Site)

private def move (e : LatticeBond) : LatticeBond := (x + e.1, e.2)

private theorem move_injective : Function.Injective (move x) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hs := congrArg Prod.snd h
  exact Prod.ext (add_left_cancel (congrArg Prod.fst h)) hs

private abbrev graph (n : ℕ) := Separation.volume betaChi (L.image (move x)) n

private def inclusion (n : ℕ) :
    ↥L ↪ ↥(Current.internalBonds (region (L.image (move x)) n)) :=
  ⟨fun e => ⟨move x e.val, contained _ n (Finset.mem_image_of_mem _ e.property)⟩,
    fun _ _ h => Subtype.ext (move_injective x (congrArg Subtype.val h))⟩

private abbrev project (n : ℕ) := relabel (projection (L.image (move x)) n)

private theorem edge (n : ℕ) (e : ↥L) :
    project L x n (relabel (x + ·) (bond L e)) =
      (graph L x n).charge (inclusion L x n e) := by
  let B := L.image (move x)
  have he : move x e.val ∈ B := Finset.mem_image_of_mem _ e.property
  obtain ⟨hx, hy⟩ := Current.mem_internal.mp (contained B n he)
  have h₁ : projection B n (x + e.val.1) = (graph L x n).left (inclusion L x n e) :=
    Subtype.ext (proj_mem B n hx)
  have h₂ : projection B n (x + target e.val) = (graph L x n).right (inclusion L x n e) := by
    rw [show x + target e.val = target (move x e.val) from (add_assoc ..).symm]
    exact Subtype.ext (proj_mem B n hy)
  rw [bond, map_div, relabel_evaluation, relabel_evaluation,project,map_div,
    relabel_evaluation,relabel_evaluation,h₁,h₂]
  rfl

private theorem lifted (n : ℕ) (m : Counts L) :
    project L x n (relabel (x + ·) (Separation.sector L m)) =
    Current.monomial (Current.direction ((graph L x n).charge ∘ inclusion L x n)) m := by
  rw [Separation.sector, Current.monomial, map_prod, map_prod, Current.monomial]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow,map_pow,Current.direction,Current.direction]
  split
  · exact congrArg (· ^ m a) (edge L x n a.1)
  · rw [map_inv,map_inv,edge]
    rfl

private def row (β : ℝ) (n : ℕ) (p : Charge Site) :=
  XY.fourier (graph L x n).charge (fun _ => β) (project L x n p)

private theorem limit_mark (hb : 0 ≤ β) (p r : Charge Site) :
    Tendsto (fun n => mark (row L x β n) p r) atTop
      (𝓝 (cov (freeState β) (cosine p) (cosine r))) := by
  have ht (u : Charge Site) : Tendsto (fun n => row L x β n u) atTop
      (𝓝 (E (freeState β) (cosine u))) :=
    Separation.tendsto_full (β := betaChi) (L.image (move x)) hb u
  rw [cov_cosine]
  exact (((ht (p*r)).add (ht (p/r))).div_const _).sub ((ht p).mul (ht r))

private theorem translated_bond (e : ↥L) :
    cosine (relabel (x + ·) (bond L e)) = bondValue 2 (move x e.val) := by
  rw [bond,map_div,relabel_evaluation,relabel_evaluation,
    show x + target e.val = target (move x e.val) from (add_assoc ..).symm]
  ext σ
  rw [bondValue_apply,inner_eq]
  rfl

theorem bound (hb : 0 < β) (hδ : 0 < δ) (hδ' : δ < 1)
    (m : Counts L) (p : Charge Site) :
    cov (freeState β) (cosine p) (cosine (relabel (x + ·) (Separation.sector L m))) ≤
      price β δ m *
        Response.raw (cosine p) β (L.image (fun e => (x + e.1,e.2))) ^ (1-δ) := by
  let B (e : ↥L) := relabel (x + ·) (bond L e)
  have ht : Tendsto (fun n => ∑ e, mark (row L x β n) p (B e)) atTop
      (𝓝 (Response.raw (cosine p) β (L.image (move x)))) := by
    rw [Response.raw,Finset.sum_image (move_injective x).injOn,← Finset.sum_coe_sort L]
    refine tendsto_finsetSum _ fun e _ => ?_
    rw [← translated_bond L x e]
    exact limit_mark L x hb.le _ _
  refine le_of_tendsto_of_tendsto (limit_mark L x hb.le p _)
    ((ht.rpow_const (.inr (sub_nonneg.mpr hδ'.le))).const_mul (price β δ m)) ?_
  refine Eventually.of_forall fun n => ?_
  have he (u : Charge Site) : mark (row L x β n) p u =
      mark (XY.fourier (graph L x n).charge (fun _ => β)) (project L x n p) (project L x n u) :=
    by simp only [mark,row,map_mul,map_div]
  simp only [he,lifted,B,edge]
  exact finite _ (fun _ => hb.le) (inclusion L x n) (fun _ => le_rfl) hb hδ hδ' _ m

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
