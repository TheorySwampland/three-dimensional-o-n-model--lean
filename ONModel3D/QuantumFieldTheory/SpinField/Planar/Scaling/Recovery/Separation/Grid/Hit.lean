module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Hit.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Choice

/-! A common finite family of magnetic patches intercepts bounded
free words on every sufficiently fine lattice. For each such word,
one prescribed colour at any one layer guarantees a visit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical QFTInfra.Foundation Metric

variable {A B W K : Set (Point 2)} {M : ℕ}

theorem gap (hA : IsCompact A) (hd : Disjoint A W) (hK : IsCompact K)
    (hk : K ⊆ W) (hn : K.Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ A, d ≤ infDist x K := by
  have hs : A ⊆ Kᶜ := fun _ hx hy => Set.disjoint_left.mp hd hx (hk hy)
  obtain ⟨d,hp,ht⟩ := hA.exists_cthickening_subset_open hK.isClosed.isOpen_compl hs
  refine ⟨d,hp,fun x hx => le_of_not_gt (fun h => ?_)⟩
  obtain ⟨z,hz,he⟩ := (infDist_lt_iff hn).mp h
  exact ht (mem_cthickening_of_dist_le _ _ _ _ hx ((dist_comm ..).trans_le he.le)) hz

theorem empty (W : Set (Point 2)) : Patch W ∅ := by
  refine ⟨by simp,by simp,Empty,inferInstance,fun _ => ∅,
    fun i => i.elim,fun i => i.elim,?_⟩
  simp

theorem hits (hW : IsOpen W) (hA : IsCompact A) (hd : Disjoint A W) (hK : IsCompact K)
    (hk : K ⊆ W) (h : ∀ x ∈ A, ∀ y ∈ B, ¬JoinedIn (closedBall 0 (M:ℝ) \ K) x y)
    (N : ℕ) :
    ∃ (r : ℝ) (X : Shift N → Set (Point 2)), 0 < r ∧ (∀ s, Patch W (X s)) ∧
      ∀ (b : Spacing), b.val ≤ r →
      ∀ (p q : Site → Fin 2 → ℝ) (Y : Shift N → Finset Site),
      (∀ x c, p x c ≠ 0 → location b x ∈ A) →
      (∀ x c, q x c ≠ 0 → location b x ∈ B) →
      (∀ s, location b ⁻¹' X s ⊆ (Y s : Set Site)) → Hit Y (M * meshRadius b) p q := by
  by_cases hn : K.Nonempty
  · obtain ⟨d,hp,he⟩ := gap hA hd hK hk hn
    obtain ⟨r,u,X,hr,hu,hX,hc⟩ := cover hW hK hk hn N d hp
    refine ⟨min 1 r,X,lt_min one_pos hr,hX,?_⟩
    intro b hb p q Y hf hg hY Λ x y c e hx hy w hw hw'
    have hx' := hf x.val c hx
    have hy' := hg y.val e hy
    obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp hb
    have hh := Section.hit hK h hx' hy' hw (fun i hi => norm_bound hb₁ (hw' i hi))
    have hs (j : Fin N) : ∃ i ∈ w, |infDist (location b i.val) K - u j| ≤ r := by
      obtain ⟨i,hi,ht⟩ := height (hb₂.trans (hu j).1.le)
        ((hu j).2.trans_le (he _ hx')) hw hh
      exact ⟨i,hi,ht.trans hb₂⟩
    choose i hi ht using hs
    choose k hk using fun j => hc j _ (ht j)
    refine ⟨k,fun s hs => ?_⟩
    obtain ⟨j,hj⟩ := hs
    exact ⟨i j,hi j,hY s (hk j s hj)⟩
  refine ⟨1,fun _ => ∅,one_pos,fun _ => empty W,?_⟩
  intro b hb p q Y hf hg hY Λ x y c e hx hy w hw hw'
  obtain ⟨_,_,z,hz,_⟩ := Section.hit hK h (hf x.val c hx) (hg y.val e hy) hw
    (fun i hi => norm_bound hb (hw' i hi))
  exact (hn ⟨z,hz⟩).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid
