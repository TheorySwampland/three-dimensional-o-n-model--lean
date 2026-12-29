module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Half.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Valid

/-! Two-hole charts with resets and the exchange of magnetic corners supply all many-hole charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code)

variable {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Resets for every splitting of a valid drawing, and the exchange of local
algebras between magnetic projections across separating lines. -/
structure Supply (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (j : space μ →ₗᵢ[ℂ] H) : Prop where
  resets : ∀ {ι : Type} [Fintype ι] (g : ι → Halo) (t : ℝ), Halo.Valid g μ t →
    ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty → ∀ X Y : Set ℂ, IsOpen X → IsOpen Y →
      Bornology.IsBounded X → Bornology.IsBounded Y →
      closure (group (fun i => (g i).outer t) I) ⊆ X →
      closure (group (fun i => (g i).outer t) Iᶜ) ⊆ Y → Disjoint (closure X) (closure Y) →
      Nonempty (Resetting Ω M D j (group (fun i => (g i).hole t) I)
        (group (fun i => (g i).hole t) Iᶜ) X Y)
  exchange : ∀ X Y : Set ℂ, IsOpen X → IsOpen Y → Bornology.IsBounded X →
    (∀ y ∈ Y, ∃ a b, X ⊆ side a b ∧ y ∈ far a b) → ∀ A ∈ M X, ∀ B ∈ M Y,
      let p := j.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint
      p * A * p * B * p = p * B * p * A * p

variable {ι : Type}

theorem group_singleton (h : ι → Set ℂ) (i : ι) : group h {i} = h i := by simp [group]

theorem group_compl (h : ι → Set ℂ) (i : ι) : group h {i}ᶜ = others h i := rfl

theorem closure_group [Finite ι] (h : ι → Set ℂ) (I : Set ι) :
    closure (group h I) = group (fun i => closure (h i)) I := by
  rw [group,I.toFinite.closure_biUnion]
  rfl

theorem group_open {h : ι → Set ℂ} (ho : ∀ i, IsOpen (h i)) (I : Set ι) : IsOpen (group h I) :=
  isOpen_biUnion fun i _ => ho i

theorem group_mono {h h' : ι → Set ℂ} (hs : ∀ i, h i ⊆ h' i) (I : Set ι) : group h I ⊆ group h' I :=
  iUnion₂_mono fun i _ => hs i

theorem group_bounded [Finite ι] {h : ι → Set ℂ} (hb : ∀ i, Bornology.IsBounded (h i)) (I : Set ι) :
    Bornology.IsBounded (group h I) :=
  (Bornology.isBounded_biUnion I.toFinite).mpr fun i _ => hb i

theorem group_apart {h : ι → Set ℂ} (hd : Pairwise fun i k => Disjoint (h i) (h k)) (I : Set ι) :
    Disjoint (group h I) (group h Iᶜ) := by
  refine disjoint_left.mpr fun w hw hw' => ?_
  obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp hw
  obtain ⟨k,hk,hwk⟩ := mem_iUnion₂.mp hw'
  exact disjoint_left.mp (hd fun he => hk (by rw [← he]; exact hi)) hwi hwk

/-- Control windows for a splitting, inside any prescribed open neighborhoods of the closed collars. -/
theorem Halo.Valid.windows [Finite ι] {g : ι → Halo} {t : ℝ} (hv : Halo.Valid g μ t) (I : Set ι)
    (N : ι → Set ℂ) (hN : ∀ i, IsOpen (N i) ∧ closure ((g i).outer t) ⊆ N i) :
    ∃ X Y : Set ℂ, IsOpen X ∧ IsOpen Y ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
      closure (group (fun i => (g i).outer t) I) ⊆ X ∧
      closure (group (fun i => (g i).outer t) Iᶜ) ⊆ Y ∧ Disjoint (closure X) (closure Y) ∧
      X ⊆ group N I ∧ Y ⊆ group N Iᶜ := by
  obtain ⟨U,hU,hd⟩ := hv.enlarge
  let V (i : ι) := U i ∩ N i
  have ho (i : ι) : IsOpen (V i) := (hU i).1.inter (hN i).1
  have hb (i : ι) : Bornology.IsBounded (V i) := (hU i).2.1.subset inter_subset_left
  have hs (i : ι) : closure ((g i).outer t) ⊆ V i := subset_inter (hU i).2.2 (hN i).2
  refine ⟨group V I,group V Iᶜ,group_open ho I,group_open ho Iᶜ,group_bounded hb I,group_bounded hb Iᶜ,
    ?_,?_,?_,group_mono (fun _ => inter_subset_right) I,group_mono (fun _ => inter_subset_right) Iᶜ⟩
  · rw [closure_group]
    exact group_mono hs I
  · rw [closure_group]
    exact group_mono hs Iᶜ
  · rw [closure_group,closure_group]
    exact group_apart (fun i k hik => (hd hik).mono (closure_mono inter_subset_left)
      (closure_mono inter_subset_left)) I

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

theorem Supply.pairing [Fintype ι] [Nontrivial ι] (S : Supply Ω M D j) {g : ι → Halo} {t : ℝ}
    (hv : Halo.Valid g μ t) (i : ι) :
    Nonempty (Pairing Ω M D j ((g i).hole t) (others (fun k => (g k).hole t) i)) := by
  obtain ⟨X,Y,hX,hY,bX,bY,hXc,hYc,hd,_,_⟩ := hv.windows {i} (fun _ => univ)
    fun _ => ⟨isOpen_univ,subset_univ _⟩
  obtain ⟨k,hk⟩ := exists_ne i
  obtain ⟨P⟩ := S.resets g t hv {i} (singleton_nonempty i) ⟨k,hk⟩ X Y hX hY bX bY hXc hYc hd
  have hP := P.toPairing
  rw [group_singleton,group_compl] at hP
  exact ⟨hP⟩

/-- Every valid drawing has a physical many-hole chart. -/
theorem Supply.many [Fintype ι] [Nontrivial ι] (S : Supply Ω M D j) (s : Sector Ω M D j)
    {g : ι → Halo} {t : ℝ} (hv : Halo.Valid g μ t) :
    Nonempty (Many Ω M D j (fun i => (g i).hole t)) := by
  classical
  exact exists_many s (fun i => (g i).hole_open t) hv.inhabited (fun _ _ hik => hv.disjoint hik)
    fun i => (S.pairing hv i).some

/-- A group separated by lines from every remaining hole has the slice dichotomy. -/
theorem Supply.slices [Fintype ι] [Nonempty ι] (S : Supply Ω M D j) (s : Sector Ω M D j)
    {g : ι → Halo} {t : ℝ} (hv : Halo.Valid g μ t) (m : Many Ω M D j (fun i => (g i).hole t))
    {I : Set ι} (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (hsep : ∀ k ∉ I, Parted (fun i => closure ((g i).outer t)) I k) :
    (m.K.chart m.E m.measurable).Slices I := by
  classical
  choose a b hl hf using hsep
  let N (i : ι) : Set ℂ := if hi : i ∈ I then ⋂ k : ↥(Iᶜ), side (a k k.property) (b k k.property)
    else far (a i hi) (b i hi)
  have hN (i : ι) : IsOpen (N i) ∧ closure ((g i).outer t) ⊆ N i := by
    by_cases hi : i ∈ I
    · simp only [N,dite_eq_left hi]
      exact ⟨isOpen_iInter_of_finite fun k => side_open _ _,
        subset_iInter fun k => hl k k.property i hi⟩
    · simp only [N,dite_eq_right hi]
      exact ⟨far_open _ _,hf i hi⟩
  obtain ⟨X,Y,hX,hY,bX,bY,hXc,hYc,hd,hXN,hYN⟩ := hv.windows I N hN
  obtain ⟨P⟩ := S.resets g t hv I hI hIc X Y hX hY bX bY hXc hYc hd
  refine m.slices s (fun i => (g i).hole_open t) hv.inhabited hI hIc P.toPairing
    (P.corners j rfl (S.exchange X Y hX hY bX fun y hy => ?_))
  obtain ⟨k,hk,hyk⟩ := mem_iUnion₂.mp (hYN hy)
  have hk' : k ∉ I := hk
  refine ⟨a k hk',b k hk',fun x hx => ?_,?_⟩
  · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hXN hx)
    simp only [N,dite_eq_left hi] at hxi
    exact mem_iInter.mp hxi ⟨k,hk⟩
  · simpa only [N,dite_eq_right hk'] using hyk

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
