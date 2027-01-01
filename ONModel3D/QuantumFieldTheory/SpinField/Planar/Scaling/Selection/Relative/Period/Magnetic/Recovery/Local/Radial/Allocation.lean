module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Operator


/-! For the inward calculation retain one local graph modulo
finite counterterms. For the outward calculation retain a continuous
functional that reads every convergent full series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]


namespace Operator

variable (R : Operator ι X)

def total (x : X) (n : ℕ) := ∑ i ∈ Finset.range n, R.shrink i x

theorem total_succ (x : X) (n : ℕ) :
    R.total x (n+1) = (∑ i ∈ Finset.range n, R.shrink (i+1) x) + R.shrink 0 x :=
  Finset.sum_range_succ' _ _

variable [CompleteSpace X]

theorem retain (x : X) : ∃ y : X, represents R.external (R.total x) y := by
  obtain ⟨v,hv⟩ := inside (x := fun k => R.shrink (k+1) x)
    (v := fun j k => R.arm k (R.column j)) (H := R.external)
    R.entry_fast (fun i => (R.arm_fast x).map (R.row i))
    (fun j => R.arm_fast (R.column j)) (R.arm_fast x) (fun _ hL => R.solves hL x)
  refine ⟨v+R.shrink 0 x,fun L hL b hb => ?_⟩
  have ht := (hb.comp (tendsto_add_atTop_nat 1)).sub_const (L (R.shrink 0 x))
  have he := hv L hL _ (ht.congr fun n => by
    rw [Function.comp_apply,R.total_succ,map_add,add_sub_cancel_right]; rfl)
  rw [map_add,he,sub_add_cancel]

theorem contact {κ : Type} [Fintype κ] (x : X) (q : κ → X) (z : ℕ → X)
    (hz : ∀ n, R.total x n - z n ∈ Submodule.span ℝ (Set.range q)) :
    ∃ y : X, represents R.external z y := by
  obtain ⟨v,hv⟩ := R.retain x
  exact counter R.external _ z q hz v hv

omit [CompleteSpace X] in
theorem far {L : X →L[ℝ] ℝ} (hL : L ∈ R.external) :
    ∃ V : X →L[ℝ] ℝ, ∀ x s, Tendsto (fun n => L (R.total x n)) atTop (𝓝 s) → V x = s := by
  let e : X →L[ℝ] (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ
  let H := LinearMap.range e.toLinearMap
  let T := fun (Q : X →L[ℝ] ℝ) (n : ℕ) => Q.comp (R.arm n)
  have ht (Q : X →L[ℝ] ℝ) : fast (T Q) :=
    R.decay.map (ContinuousLinearMap.compL ℝ X X ℝ Q)
  obtain ⟨v,hv⟩ := outside (x := fun k => L.comp (R.shrink (k+1)))
    (u := fun j k => L (R.arm k (R.column j))) (v := fun j => T (R.row j))
    (H := H) R.entry_fast (fun j => (R.arm_fast (R.column j)).map L)
    (fun j => ht (R.row j)) (ht L) (by
      rintro _ ⟨x,rfl⟩
      exact R.solves hL x)
  refine ⟨v + L.comp (R.shrink 0),fun x b hb => ?_⟩
  have ht' := (hb.comp (tendsto_add_atTop_nat 1)).sub_const (L (R.shrink 0 x))
  have he : v x = b - L (R.shrink 0 x) := by
    refine hv (e x) ⟨x,rfl⟩ _ (ht'.congr fun n => ?_)
    simp only [Function.comp_apply,R.total_succ,map_add,add_sub_cancel_right,map_sum,
      partialSum,e,ContinuousLinearMap.apply_apply,ContinuousLinearMap.comp_apply]
  rw [_root_.add_apply,ContinuousLinearMap.comp_apply,he,sub_add_cancel]

end Operator

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
