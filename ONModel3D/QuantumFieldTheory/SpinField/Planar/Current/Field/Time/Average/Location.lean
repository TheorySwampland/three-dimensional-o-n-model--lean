module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Piece

/-! Lift a permutation of the physical labels to their original
lattice positions. This retains all spacing conditions without an
injectivity assumption on the graph chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open NonGaussian.NearLeg
variable {V : Type} {P : Site → V} {D : Finset Site} {r : ℝ} {y : Site}
    {A B L : List V} {m l : ℕ}

def Apart (D : Finset Site) (P : Site → V) (r : ℝ) (y : Site) (z : V) : Prop :=
  ∃ x ∈ D, P x = z ∧ r ≤ dist x y

def Located (D : Finset Site) (P : Site → V) (r : ℝ) (y : Site) (L : List V) : Prop :=
  ∃ X : List Site, X.map P = L ∧ (∀ x ∈ X, x ∈ D ∧ r ≤ dist x y) ∧
    X.Pairwise fun x z => r ≤ dist x z

theorem Located.marks_of {x : Fin m → ↥D} (hs : separated l x)
    (he : ∀ i, (l:ℝ) ≤ dist (x i).val y) :
    Located D P l y (marks P x) := by
  refine ⟨List.ofFn fun i => (x i).val,?_,?_,List.pairwise_ofFn.mpr fun _ _ h => hs h.ne⟩
  · rw [List.map_ofFn]; rfl
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact ⟨(x i).property,he i⟩

theorem Located.perm (h : Located D P r y L) (hp : L.Perm A) : Located D P r y A := by
  obtain ⟨X,rfl,hx,hs⟩ := h
  have hm := List.mem_permutations.mpr hp.symm
  rw [← List.map_permutations] at hm
  obtain ⟨Y,hy,rfl⟩ := List.mem_map.mp hm
  have hY := (List.mem_permutations.mp hy).symm
  refine ⟨Y,rfl,fun _ hz => hx _ (hY.mem_iff.mpr hz),hY.pairwise hs ?_⟩
  exact fun {_ _} he => by rwa [dist_comm]

theorem Located.labels (h : Located D P r y L) (hp : L.Perm (A ++ B)) :
    ∃ X Y : List Site, X.map P = A ∧ Y.map P = B ∧
      (∀ x ∈ X ++ Y, x ∈ D ∧ r ≤ dist x y) ∧
      (X ++ Y).Pairwise fun x z => r ≤ dist x z := by
  obtain ⟨Z,hZ,hz,hs⟩ := h.perm hp
  obtain ⟨X,Y,rfl,hA,hB⟩ := List.map_eq_append_iff.mp hZ
  exact ⟨X,Y,hA,hB,hz,hs⟩

theorem Located.hereditary (D : Finset Site) (P : Site → V) (r : ℝ) (y : Site) :
    Hereditary (Located D P r y) := by
  intro L A B h hp
  obtain ⟨X,Y,hA,hB,hz,hs⟩ := h.labels hp
  obtain ⟨hx,hy,_⟩ := List.pairwise_append.mp hs
  exact ⟨⟨X,hA,fun _ h => hz _ (List.mem_append_left _ h),hx⟩,
    ⟨Y,hB,fun _ h => hz _ (List.mem_append_right _ h),hy⟩⟩

theorem Located.apart (h : Located D P r y L) {z : V} (hz : z ∈ L) : Apart D P r y z := by
  obtain ⟨X,rfl,hx,_⟩ := h
  obtain ⟨x,hm,he⟩ := List.mem_map.mp hz
  exact ⟨x,(hx _ hm).1,he,(hx _ hm).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
