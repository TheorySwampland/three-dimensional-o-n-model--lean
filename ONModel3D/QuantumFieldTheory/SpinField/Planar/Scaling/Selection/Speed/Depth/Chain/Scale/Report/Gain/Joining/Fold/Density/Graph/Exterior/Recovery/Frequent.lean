module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Record

/-! Select growing observation windows from eventual measurements, or from frequently failing ones on a finer cluster. Both constructions use only finite intersections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter
open scoped Classical

section

variable {l : Filter ℕ}

theorem diagonal (hl : l ≤ atTop) {Q : ℕ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ s in l, Q n s) :
    ∃ N : ℕ → ℕ, Tendsto N l atTop ∧ ∀ᶠ s in l, Q (N s) s := by
  let D := fun s => (Finset.range (s+1)).filter (fun i => Q i s)
  let N := fun s => if h : (D s).Nonempty then (D s).max' h else 0
  have hm (n : ℕ) : ∀ᶠ s in l, n ∈ D s := by
    filter_upwards [h n,(eventually_ge_atTop n).filter_mono hl] with s hs hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr hn,hs⟩
  refine ⟨N,tendsto_atTop.2 fun n => ?_,?_⟩
  · filter_upwards [hm n] with s hs
    change n ≤ N s
    rw [show N s = (D s).max' ⟨n,hs⟩ from dite_eq_left ⟨n,hs⟩]
    exact Finset.le_max' _ _ hs
  filter_upwards [hm 0] with s hs
  have he : N s ∈ D s := by
    unfold N
    rw [dite_eq_left (show (D s).Nonempty from ⟨0,hs⟩)]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp he).2

theorem select (hl : l ≤ atTop) {P : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : ∀ n, ∀ᶠ B in atTop, ∀ᶠ D in atTop, ∀ᶠ s in l, P n B D s) :
    ∃ N b d : ℕ → ℕ, Tendsto N l atTop ∧ Tendsto b l atTop ∧ Tendsto d l atTop ∧
      (∀ s, N s ≤ b s) ∧ (∀ s, b s ≤ d s) ∧ ∀ᶠ s in l, P (N s) (b s) (d s) s := by
  choose B hb he using fun n => ((eventually_ge_atTop n).and (h n)).exists
  choose D hd hm using fun n => ((eventually_ge_atTop (B n)).and (he n)).exists
  obtain ⟨N,hn,hq⟩ := diagonal hl hm
  have hu : Tendsto (B ∘ N) l atTop :=
    tendsto_atTop_mono (fun s => hb (N s)) hn
  exact ⟨N,B ∘ N,D ∘ N,hn,hu,tendsto_atTop_mono (fun s => hd (N s)) hu,
    fun s => hb (N s),fun s => hd (N s),hq⟩

end

section

theorem frequent_diagonal {l : Filter ℕ} (hl : l ≤ atTop) {Q : ℕ → ℕ → Prop}
    (h : ∀ n, ∃ᶠ s in l, Q n s) :
    ∃ g : Filter ℕ, g ≤ l ∧ g.NeBot ∧ ∃ N : ℕ → ℕ, Tendsto N g atTop ∧
      ∀ᶠ s in g, Q (N s) s := by
  let D := fun s => (Finset.range (s+1)).filter (fun i => Q i s)
  let N := fun s => if h : (D s).Nonempty then (D s).max' h else 0
  have hm (n : ℕ) : ∃ᶠ s in l, n ≤ N s := by
    refine ((h n).and_eventually ((eventually_ge_atTop n).filter_mono hl)).mono ?_
    intro s hs
    have h₁ : n ∈ D s := Finset.mem_filter.mpr
      ⟨Finset.mem_range_succ_iff.mpr hs.2,hs.1⟩
    change n ≤ N s
    rw [show N s = (D s).max' ⟨n,h₁⟩ from dite_eq_left ⟨n,h₁⟩]
    exact Finset.le_max' _ _ h₁
  let g := l ⊓ comap N atTop
  have hg : g.NeBot := by
    refine neBot_inf_comap_iff_map.mpr (inf_neBot_iff_frequently_right.mpr ?_)
    intro p hp
    obtain ⟨n,hp⟩ := eventually_atTop.1 hp
    exact frequently_map.mpr ((hm n).mono fun s hs => hp _ hs)
  have ht : Tendsto N g atTop := tendsto_comap.mono_left inf_le_right
  refine ⟨g,inf_le_left,hg,N,ht,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with s hs
  have hh : (D s).Nonempty := by
    by_contra hh
    change 1 ≤ N s at hs
    rw [show N s = 0 from dite_eq_right hh] at hs
    omega
  have he : N s ∈ D s := by
    unfold N
    rw [dite_eq_left hh]
    exact Finset.max'_mem _ _
  exact (Finset.mem_filter.mp he).2

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
