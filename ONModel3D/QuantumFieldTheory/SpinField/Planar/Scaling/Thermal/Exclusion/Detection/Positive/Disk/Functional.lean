module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Stable
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A real entry acting on a given section can be tested with any
continuous function on its range. Polynomial approximation uses
only iterates of operators preserving the physical subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Disk.Cone (Member member_of_approx)
open Polynomial

variable {ι : Type*} {l : Filter ι} {P : Fiber} {F : Frame P l} {d : ι → ℕ}
  {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i} {a : ∀ i, Base (S i) → ℝ}
  {T U : ι → State → State} {v w : ι → State}

theorem Stable.polynomial (ht : Stable F S hd T) (hv : Member F v)
    (he : ∀ i, Multiple (S i) (hd i) (T i (v i)) (v i) (a i))
    (p : ℝ[X]) :
    ∃ z, Member F z ∧ ∀ i, Multiple (S i) (hd i) (z i) (v i) (fun x => p.eval (a i x)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨_,hv.scale c,fun i => ?_⟩
    simp only [eval_C]
    exact Multiple.scale _ _
  | add p q hp hq =>
    obtain ⟨z,hz,h₁⟩ := hp
    obtain ⟨b,hb,h₂⟩ := hq
    refine ⟨_,hz.add hb,fun i => ?_⟩
    simp only [eval_add]
    exact (h₁ i).add (h₂ i)
  | monomial n c ih =>
    obtain ⟨z,hz,h₁⟩ := ih
    refine ⟨_,ht.carries _ hz,fun i => ?_⟩
    simp only [pow_succ,← mul_assoc,eval_mul,eval_X]
    simpa only [eval_mul,eval_X] using
      (ht.multiple i _ _ _ (h₁ i)).trans (he i)

variable {u : Ultrafilter ι} {A : Frame P (u : Filter ι)} [CompleteSpace P.E]

theorem Stable.functional (ht : Stable A S hd T) (hu : Stable A S hd U) (hv : Member A v)
    (he : ∀ i, Multiple (S i) (hd i) (T i (v i)) (v i) (a i))
    (ha : ∀ i x, |a i x| ≤ 1)
    {f : ℝ → ℝ} (hf : Continuous f)
    (hw : ∀ i, Multiple (S i) (hd i) (w i) (U i (v i)) (fun x => f (a i x))) :
    Member A w := by
  refine member_of_approx fun ε hε => ?_
  obtain ⟨B,hB,hb⟩ := (hu.carries _ hv).bounded
  let δ := ε / (B+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f hf.continuousOn δ hδ
  obtain ⟨z,hz,hs⟩ := ht.polynomial hv he p
  refine ⟨_,hu.carries _ hz,?_⟩
  filter_upwards [hb] with i hi
  rw [dist_comm]
  have hd' := (hu.multiple i _ _ _ (hs i)).dist (hw i)
    (fun x => (hp _ (abs_le.mp (ha i x))).le)
  exact hd'.trans ((mul_le_mul_of_nonneg_left (hi.trans (lt_add_one _).le) hδ.le).trans_eq
    (div_mul_cancel₀ _ (by positivity)))

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
