module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Approach

/-! Assemble a finite return operator from the two types of marked columns and the unshifted second column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology

variable {K U X I : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℝ} {l : Filter I}

def first (K U : Type*) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup U] [NormedSpace ℝ U] : K × U →L[ℝ] K × U :=
  (ContinuousLinearMap.inl ℝ K U).comp (ContinuousLinearMap.fst ℝ K U)

def second (M : U →L[ℝ] K) : K × U →L[ℝ] K × U :=
  ((ContinuousLinearMap.inl ℝ K U).comp M - ContinuousLinearMap.inr ℝ K U).comp
    (ContinuousLinearMap.snd ℝ K U)

/-- The first column has an additional radial step. The second has
an initial term and is then passed through the complement. -/
def block (A : ℕ → K × U →L[ℝ] X) (B : U →L[ℝ] X) (M : U →L[ℝ] K) (n : ℕ) :=
  (A n).comp (first K U) + delay (-(B.comp (ContinuousLinearMap.snd ℝ K U)))
    (fun j => (A j).comp (second M)) n

theorem block_zero (A : ℕ → K × U →L[ℝ] X) (B : U →L[ℝ] X) (M : U →L[ℝ] K) (z : K × U) :
    block A B M 0 z = A 0 (z.1,0) - B z.2 := by
  rw [sub_eq_add_neg]
  rfl

theorem block_succ (A : ℕ → K × U →L[ℝ] X) (B : U →L[ℝ] X) (M : U →L[ℝ] K)
    (n : ℕ) (z : K × U) :
    block A B M (n+1) z = A (n+1) (z.1,0) + A n (M z.2,-z.2) := by
  have he : second M z = (M z.2,-z.2) := by
    change (M z.2,(0:U)) - (0,z.2) = _
    exact Prod.ext (sub_zero _) (zero_sub _)
  change A (n+1) (z.1,0) + A n (second M z) = _
  rw [he]

theorem Decay.block {A : ℕ → K × U →L[ℝ] X} (ha : Decay r A) (hr : 0 < r)
    (B : U →L[ℝ] X) (M : U →L[ℝ] K) : Decay r (Cut.block A B M) :=
  (ha.pre (first K U)).add ((ha.pre (second M)).delay hr _)

theorem Varies.block {A : I → ℕ → K × U →L[ℝ] X} {A₀ : ℕ → K × U →L[ℝ] X}
    (ha : Varies l r A A₀) (hr : 0 < r)
    {B : I → U →L[ℝ] X} {B₀ : U →L[ℝ] X} (hb : Tendsto B l (𝓝 B₀))
    {M : I → U →L[ℝ] K} {M₀ : U →L[ℝ] K} (hm : Tendsto M l (𝓝 M₀)) :
    Varies l r (fun i => Cut.block (A i) (B i) (M i)) (Cut.block A₀ B₀ M₀) := by
  have hl : Tendsto (fun _ : I => first K U) l (𝓝 (first K U)) := tendsto_const_nhds
  have hs : Tendsto (fun i => second (M i)) l (𝓝 (second M₀)) :=
    tendsto_comp ((tendsto_comp tendsto_const_nhds hm).sub tendsto_const_nhds) tendsto_const_nhds
  have hi : Tendsto (fun i => -((B i).comp (ContinuousLinearMap.snd ℝ K U))) l
      (𝓝 (-(B₀.comp (ContinuousLinearMap.snd ℝ K U)))) :=
    (tendsto_comp hb tendsto_const_nhds).neg
  exact (ha.pre hl).add ((ha.pre hs).delay hr hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
