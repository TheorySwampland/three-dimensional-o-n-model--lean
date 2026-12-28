module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving

/-! A compact set in a separated union splits into compact pieces in
the individual sets. The corresponding moving records retain each piece
and stay uniformly close to their respective limiting sets. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical Filter QFTInfra.Foundation

variable {I : Type} {D E K : Set (Point 2)} {a : ℕ → Spacing}
    {A B : ℕ → Set Site}

theorem Moving.compact (h : Moving D a A) (hk : IsCompact K) (hs : K ⊆ D) :
    ∀ᶠ n in atTop, location (a n) ⁻¹' K ⊆ A n := by
  obtain ⟨u,v,e,_,hu,hv,⟨rfl,he⟩|⟨rfl,he⟩⟩ := h
  · filter_upwards [Placement.stable Placement.inside_open hu hv hk hs,he]
      with n hn hn'
    rw [hn']
    exact fun _ hx => (Placement.mem_physical (b := a n)).mpr fun j =>
      ⟨(hn hx j).1.le,(hn hx j).2.le⟩
  filter_upwards [Placement.stable Placement.outside_open hu hv hk hs,he]
    with n hn hn'
  rw [hn']
  intro x hx he
  obtain ⟨j,hj⟩ := hn hx
  have hy := (Placement.mem_physical (b := a n)).mp he j
  exact hj.elim (not_lt_of_ge hy.1) (not_lt_of_ge hy.2)

theorem Near.union (h : Near D a A) (h' : Near E a B) :
    Near (D ∪ E) a (fun n => A n ∪ B n) := by
  intro d hd
  filter_upwards [h d hd,h' d hd] with n hn hn' x hx
  rcases hx with hx|hx
  · obtain ⟨y,hy,hxy⟩ := hn x hx
    exact ⟨y,.inl hy,hxy⟩
  obtain ⟨y,hy,hxy⟩ := hn' x hx
  exact ⟨y,.inr hy,hxy⟩

variable [Finite I] {U : I → Set (Point 2)} {T : ℕ → I → Set Site}

theorem Near.iUnion (h : ∀ i, Near (U i) a (fun n => T n i)) :
    Near (⋃ i, U i) a (fun n => ⋃ i, T n i) := by
  intro d hd
  filter_upwards [eventually_all.mpr fun i => h i d hd] with n hn x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨y,hy,hxy⟩ := hn i x hi
  exact ⟨y,Set.mem_iUnion.mpr ⟨i,hy⟩,hxy⟩

theorem Near.others (h : ∀ i, Near (U i) a (fun n => T n i)) (hB : Near E a B)
    (i : I) :
    Near (Unit.others U E i) a (fun n => B n ∪ ⋃ j : {j // j ≠ i}, T n j.val) :=
  hB.union (Near.iUnion fun j : {j // j ≠ i} => h j.val)

theorem Moving.union_compact (h : ∀ i, Moving (U i) a (fun n => T n i))
    (hd : Pairwise fun i j => Disjoint (closure (U i)) (closure (U j)))
    (hk : IsCompact K) (hs : K ⊆ ⋃ i, U i) :
    ∀ᶠ n in atTop, location (a n) ⁻¹' K ⊆ ⋃ i, T n i := by
  have hm (i : I) : K ∩ closure (U i) ⊆ U i := by
    rintro x ⟨hx,hy⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs hx)
    obtain rfl|hne := eq_or_ne j i
    · exact hj
    exact (Set.disjoint_left.mp (hd hne) (subset_closure hj) hy).elim
  filter_upwards [eventually_all.mpr fun i =>
    (h i).compact (hk.inter_right isClosed_closure) (hm i)] with n hn x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
  exact Set.mem_iUnion.mpr ⟨i,hn i ⟨hx,subset_closure hi⟩⟩

theorem Moving.union_contains (h : ∀ i, Moving (U i) a (fun n => T n i))
    (hd : Pairwise fun i j => Disjoint (closure (U i)) (closure (U j))) :
    Contains (⋃ i, U i) a (fun n => ⋃ i, T n i) :=
  fun _ hf => union_compact h hd hf.1 hf.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
