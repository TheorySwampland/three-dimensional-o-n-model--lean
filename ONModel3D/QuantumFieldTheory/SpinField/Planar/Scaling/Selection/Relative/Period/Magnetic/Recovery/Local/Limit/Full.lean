module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Transfer


/-! Take the depth limit on finite windows first. The independent
lattice derivative supplies summability on the full index set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}


variable {I : Type} {A : ℕ → E →L[ℝ] E} {B : ℕ → E} {C : Cell E I} {a c : ℝ}

theorem summable_gap (h : Fine C x a) (s : Finset I)
    (hp : ∀ i ∉ s, C.probe i = 0) : Summable C.gap := by
  obtain ⟨r,hr,he⟩ := h.full
  refine hr.summable.congr_cofinite ?_
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
  have ht := he i
  rw [hp i hi] at ht
  simp only [_root_.zero_apply,zero_add] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem finite_pass {r v : ℕ → I → ℝ} {g t : I → ℝ} {s : ℕ → Finset I}
    {p : ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hr : ∀ i, Tendsto (fun j => r j i) atTop (𝓝 (g i)))
    (hv : ∀ i, Tendsto (fun j => v j i) atTop (𝓝 (t i)))
    (hs : Tendsto s atTop atTop)
    (hp : Tendsto p atTop (𝓝 c))
    (he : ∀ n j, (∑ i ∈ s n, (r j i + v j i)) + R n j = p j)
    (ht : ∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 0) ∧
      ∀ n, Tendsto (R n) atTop (𝓝 (Q n)))
    (hg : Summable g) (hm : Summable t) :
    HasSum (fun i => g i + t i) c := by
  obtain ⟨Q,hQ,hq⟩ := ht
  have hh (n) : (∑ i ∈ s n, (g i + t i)) + Q n = c := by
    refine tendsto_nhds_unique ?_ hp
    exact ((tendsto_finsetSum _ fun i _ => (hr i).add (hv i)).add (hq n)).congr
      (fun j => he n j)
  obtain ⟨z,hz⟩ := hg.add hm
  have hz' : Tendsto (fun n => (∑ i ∈ s n, (g i + t i)) + Q n) atTop (𝓝 (z+0)) :=
    (hz.comp hs).add hQ
  have hzc : z + 0 = c := tendsto_nhds_unique (hz'.congr hh) tendsto_const_nhds
  rw [add_zero] at hzc
  exact hzc ▸ hz

variable [CompleteSpace E]

theorem complete (h : Approach C A T B) (d : E)
    (hh : ∀ j, orbit C A T B d j - C.project (orbit C A T B d j) - C.background ∈ C.kernel)
    (P : ℕ → I → E →L[ℝ] ℝ) (V : ℕ → I → ℝ) (s : ℕ → Finset I)
    (p : ℕ → ℝ) (R : ℕ → ℕ → ℝ)
    (hr : ∀ i, Tendsto (fun j => P j i) atTop (𝓝 (C.probe i)))
    (hv : ∀ i, Tendsto (fun j => V j i) atTop (𝓝 (C.gap i)))
    (hs : Tendsto s atTop atTop)
    (hp : Tendsto p atTop (𝓝 c))
    (he : ∀ n j, (∑ i ∈ s n, (P j i (orbit C A T B d j) + V j i)) + R n j = p j)
    (ht : ∃ Q : ℕ → ℝ, Tendsto Q atTop (𝓝 0) ∧
      ∀ n, Tendsto (R n) atTop (𝓝 (Q n)))
    (hf : Fine C x a) (D : Finset I) (hd : ∀ i ∉ D, C.probe i = 0) :
    Response C (response C) c := by
  obtain ⟨h₁,h₂⟩ := recover h d hh
  refine ⟨h₁,h₂,finite_pass (r := fun j i => P j i (orbit C A T B d j))
    (fun i => converge_apply (hr i) (orbit_limit h d)) hv hs hp he ht ?_ (summable_gap hf D hd)⟩
  exact summable_of_ne_finset_zero (s := D) fun i hi => by rw [hd i hi]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
