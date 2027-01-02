module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Table

/-! Restrict a finite circular chart to one of its resolved
regions. The nonempty tiles there, their labels, and every
algebra assembled from them are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart

open Set Metric
open Refined.Cell (tile algebra pack index Resolves Fine)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {A V E T : Set ℂ} {r b u : ℝ} {j : Finset ι} {S : Finset (Finset ι)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {f : Finset (Finset ι) → ℝ}

def clip (V : Set ℂ) (D : ι → Set ℂ) (i : ι) := V ∩ D i

omit [DecidableEq ι] [Fintype ι] in
theorem listing (h : Mesh.Listing A D) (ho : IsOpen V) (hc : Circles (frontier V)) :
    Mesh.Listing V (clip V D) :=
  ⟨fun i => ho.inter (h.opened i),fun _ => inter_subset_left,
    fun i => hc.frontier_inter (h.circles i)⟩

variable (h : Resolves A D V)
include h

omit [Fintype ι] in
theorem cut (j : Finset ι) : tile V (clip V D) j = V ∩ tile A D j := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,h.inside hz.1,mem_iInter.mpr fun i => ?_⟩
    have hi := mem_iInter.mp hz.2 i
    by_cases hh : i ∈ j
    · rw [ite_eq_left hh] at hi ⊢
      exact hi.2
    rw [ite_eq_right hh] at hi ⊢
    exact fun ht => hi (h.opened.inter_closure ⟨hz.1,ht⟩)
  intro hz
  refine ⟨hz.1,mem_iInter.mpr fun i => ?_⟩
  have hi := mem_iInter.mp hz.2.2 i
  by_cases hh : i ∈ j
  · rw [ite_eq_left hh] at hi ⊢
    exact ⟨hz.1,hi⟩
  rw [ite_eq_right hh] at hi ⊢
  exact fun ht => hi (closure_mono inter_subset_right ht)

omit [Fintype ι] in
theorem fine (hf : Fine (tile A D) r) : Fine (tile V (clip V D)) r := by
  intro i z hz w hw
  rw [cut h] at hz hw
  exact hf i _ hz.2 _ hw.2

theorem piece (hj : j ∈ index A D V) : tile V (clip V D) j = tile A D j := by
  rw [cut h,inter_eq_right.mpr (h.piece hj)]

theorem indexed (he : E ⊆ V) : index V (clip V D) E = index A D E := by
  ext j
  rw [Cell.mem_index,Cell.mem_index,cut h]
  exact ⟨fun ⟨z,hz,hv⟩ => ⟨z,hz.2,hv⟩,fun ⟨z,hz,hv⟩ => ⟨z,⟨he hv,hz⟩,hv⟩⟩

omit [Fintype ι] in
theorem resolves (d : Resolves A D E) (he : E ⊆ V) : Resolves V (clip V D) E := by
  refine ⟨d.opened,he,fun j => ?_⟩
  rw [cut h]
  exact (d.whole j).imp (fun hl => inter_subset_right.trans hl) (fun hl => inter_subset_right.trans hl)

theorem cells (M : Set ℂ → VonNeumannAlgebra H) (hs : S ⊆ index A D V) :
    algebra M V (clip V D) S = algebra M A D S := by
  unfold algebra pack
  refine congrArg M (iUnion_congr fun j => iUnion_congr fun hj => ?_)
  exact piece h (hs hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Subchart
end
