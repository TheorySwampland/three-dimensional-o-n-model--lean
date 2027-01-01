module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Counter


/-! Use the same representative on every finite iterate and
on its limit. The proof requires no exchange of two infinite sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}

open Radial

variable {H I : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p : Submodule ℝ (H →L[ℝ] ℝ)} {z : ℕ → H} {y : H} {L : H →L[ℝ] ℝ}

theorem shell_sum (h : represents p z y) {s : ℝ} {f : I → ℝ} (hs : HasSum f s)
    (t : ℕ → Finset I) (ht : Tendsto t atTop atTop) (hL : L ∈ p)
    (he : ∀ n, L (z n) = (∑ i ∈ t n, f i) - ∑ i ∈ t 0, f i) :
    s = (∑ i ∈ t 0, f i) + L y := by
  have hm := ((hs.comp ht).sub_const (∑ i ∈ t 0, f i)).congr
    (fun n => (he n).symm)
  exact (eq_sub_iff_add_eq'.mp (h L hL _ hm)).symm

variable [CompleteSpace E] {A : ℕ → E →L[ℝ] E} {B : ℕ → E}
    {C : Cell E I} {a c : ℝ}

theorem shell_response (h : Approach C A T B) (d : E)
    (hh : ∀ j, orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel)
    (P : ℕ → I → E →L[ℝ] ℝ) (V : ℕ → I → ℝ) (s : ℕ → Finset I)
    (q : ℕ → ℝ) (U : ℕ → H →L[ℝ] ℝ)
    (hr : ∀ i, Tendsto (fun j => P j i) atTop (𝓝 (C.probe i)))
    (hv : ∀ i, Tendsto (fun j => V j i) atTop (𝓝 (C.gap i)))
    (hs : Tendsto s atTop atTop) (hq : Tendsto q atTop (𝓝 c))
    (hu : Tendsto U atTop (𝓝 L))
    (he : ∀ j, HasSum (fun i => P j i (orbit C A T B d j) + V j i) (q j))
    (hz : represents p z y) (hp : ∀ j, U j ∈ p) (hl : L ∈ p)
    (hk : ∀ n j, U j (z n) = (∑ i ∈ s n, V j i) - ∑ i ∈ s 0, V j i)
    (hf : Fine C x a) (hd : ∀ i ∉ s 0, C.probe i = 0)
    (hj : ∀ j i, i ∉ s 0 → P j i = 0) (hm : ∀ n, s 0 ⊆ s n) :
    Response C (response C) c := by

  let W := fun j i => P j i (orbit C A T B d j) + V j i
  have ht j n : U j (z n) = (∑ i ∈ s n, W j i) - ∑ i ∈ s 0, W j i := by
    have hd' : (∑ i ∈ s 0, P j i (orbit C A T B d j)) =
        ∑ i ∈ s n, P j i (orbit C A T B d j) :=
      Finset.sum_subset (hm n) fun i _ hi => by rw [hj j i hi]; rfl
    simp only [W,Finset.sum_add_distrib,hk n j,hd',add_sub_add_left_eq_sub]
  have hv' (n) :
      L (z n) = (∑ i ∈ s n, C.gap i) - ∑ i ∈ s 0, C.gap i := by
    refine tendsto_nhds_unique (converge_apply hu (tendsto_const_nhds (x := z n))) ?_
    exact ((tendsto_finsetSum _ fun i _ => hv i).sub
      (tendsto_finsetSum _ fun i _ => hv i)).congr fun j => (hk n j).symm
  obtain ⟨c',hc⟩ := summable_gap hf (s 0) hd
  have hh' : HasSum (fun i => C.probe i (response C) + C.gap i)
      ((∑ i ∈ s 0, C.probe i (response C)) + c') :=
    (hasSum_sum_of_ne_finset_zero (fun i hi => by rw [hd i hi]; rfl)).add hc
  obtain ⟨h₁,h₂⟩ := recover h d hh
  refine ⟨h₁,h₂,?_⟩
  have hu' := (tendsto_finsetSum (s 0) fun i _ =>
    (converge_apply (hr i) (orbit_limit h d)).add (hv i)).add
      (converge_apply hu (tendsto_const_nhds (x := y)))
  have hy := tendsto_nhds_unique hq (hu'.congr fun j =>
    (shell_sum hz (he j) s hs (hp j) (ht j)).symm)
  rw [Finset.sum_add_distrib,add_assoc,← shell_sum hz hc s hs hl hv'] at hy
  exact hy.symm ▸ hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
