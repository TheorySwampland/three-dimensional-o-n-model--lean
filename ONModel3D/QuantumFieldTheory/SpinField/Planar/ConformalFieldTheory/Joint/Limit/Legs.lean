module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Definition

/-!
# Finite combinations of magnetic pairs with a common center

A pair is placed at two opposite ends of the first position. Its center
moves with both ends, so a derivative in the center acts on two spins.
At a fixed physical width the lattice words with such pairs converge
with all differences. A diagonal choice of the spacing then reduces the
limit of small widths to pairs of vanishing physical size.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Compact (Matched)
open scoped Topology

/-- The two ends of a pair in place of the first position. -/
def ends {V : Type*} [AddGroup V] (u : V) {n : ℕ} (x : Fin (n + 1) → V) : Fin (n + 2) → V :=
  Fin.cons (x 0 + u) (Fin.cons (x 0 - u) (Fin.tail x))

/-- A finite combination of spin pairs. Both spins carry a component. -/
structure Legs (ι : Type) where
  weight : ι → ℝ
  arm : ι → Point 2
  first : ι → Fin 2
  second : ι → Fin 2

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ} {ι : Type} [Fintype ι]

/-- The labels of a word with one pair. -/
def Legs.label (L : Legs ι) (i : ι) (l : Fin n → Label) : Fin (n + 2) → Label :=
  Fin.cons (spin (L.first i)) (Fin.cons (spin (L.second i)) l)

/-- The combination of pairs in the presence of the labels l. -/
def Legs.split (L : Legs ι) (G : Mixed) (l : Fin n → Label) (x : Config 2 (n + 1)) : ℝ :=
  ∑ i, L.weight i * G (n + 2) (L.label i l) (ends (L.arm i) x)

/-- The same combination on the lattice, with integer ends. -/
def Legs.read (L : Legs ι) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (w : ι → Site)
    (l : Fin n → Label) (x : Fin (n + 1) → Site) : ℝ :=
  ∑ i, L.weight i * latticeCorrelation ν (observable z U) b (L.label i l) (ends (w i) x)

/-- Both spins follow the first position. -/
def follow : Fin (n + 2) → Fin (n + 1) := Fin.cons 0 id

/-- The displacements of the two spins. -/
def spread {V : Type*} [AddGroup V] (u : V) : Fin (n + 2) → V :=
  Fin.cons u (Fin.cons (-u) fun _ => 0)

theorem ends_eq {V : Type*} [AddGroup V] (u : V) (x : Fin (n + 1) → V) :
    ends u x = x ∘ follow + spread u := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · rfl
  · exact sub_eq_add_neg _ _
  · exact (add_zero _).symm

theorem ends_injective {u : Point 2} {x : Config 2 (n + 1)} (hu : u ≠ 0)
    (h : Function.Injective (Fin.cons (x 0 + u) (Fin.tail x) : Config 2 (n + 1)))
    (h' : Function.Injective (Fin.cons (x 0 - u) (Fin.tail x) : Config 2 (n + 1))) :
    Function.Injective (ends u x) := by
  refine Fin.cons_injective_iff.mpr ⟨?_, h'⟩
  rintro ⟨j, hj⟩
  revert hj
  refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j
  · simp only [Fin.cons_zero, sub_eq_add_neg, add_right_inj] at hj
    exact hu (self_eq_neg.mp hj.symm)
  · exact (Fin.cons_injective_iff.mp h).1 ⟨j, hj⟩

/-- Short pairs near a separated configuration keep all points distinct. -/
theorem ends_eventually {κ : Type*} {f : Filter κ} {x : κ → Config 2 (n + 1)}
    {y : Config 2 (n + 1)} (hy : Function.Injective y) (hx : Tendsto x f (𝓝 y))
    {u : κ → Point 2} (hu : Tendsto u f (𝓝 0)) (h : ∀ᶠ j in f, u j ≠ 0) :
    ∀ᶠ j in f, Function.Injective (ends (u j) (x j)) := by
  have hy' : (Fin.cons (y 0) (Fin.tail y) : Config 2 (n + 1)) = y := Fin.cons_self_tail y
  have ht (v : κ → Point 2) (hv : Tendsto v f (𝓝 (y 0))) : Tendsto
      (fun j => (Fin.cons (v j) (Fin.tail (x j)) : Config 2 (n + 1))) f (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hv
    · exact tendsto_pi_nhds.mp hx i.succ
  have h₀ := tendsto_pi_nhds.mp hx 0
  have h₁ := ht (fun j => x j 0 + u j) (by simpa only [add_zero] using h₀.add hu)
  have h₂ := ht (fun j => x j 0 - u j) (by simpa only [sub_zero] using h₀.sub hu)
  have ho := (isOpen_injective_config (n + 1)).mem_nhds hy
  filter_upwards [h, h₁ ho, h₂ ho] with j hj hj₁ hj₂
  exact ends_injective hj hj₁ hj₂

theorem spread_tendsto {w : ℕ → Site} {u : Point 2}
    (hw : Tendsto (fun k => position (a k) (w k)) atTop (𝓝 u)) :
    Tendsto (fun k => position (a k) ∘ (spread (w k) : Fin (n + 2) → Site)) atTop
      (𝓝 (spread u)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  refine Fin.cases hw (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · refine hw.neg.congr fun k => ?_
    funext j
    simp [position, spread]
  · refine tendsto_const_nhds.congr fun k => ?_
    funext j
    simp [position, spread]

/-- At a fixed physical width all differences converge. -/
theorem Legs.matched (hG : IsLimit ν z U a G) (ha : Vanishing a) (L : Legs ι)
    {w : ℕ → ι → Site} (hw : ∀ i, Tendsto (fun k => position (a k) (w k i)) atTop (𝓝 (L.arm i)))
    (l : Fin n → Label) {x : Config 2 (n + 1)}
    (hx : ∀ i, Function.Injective (ends (L.arm i) x)) :
    Matched a (fun k => L.read ν z U (a k) (w k) l) (L.split G l) x := by
  refine Matched.sum (c := fun _ => L.weight) (V := fun i k X =>
    latticeCorrelation ν (observable z U) (a k) (L.label i l) (ends (w k i) X))
    (W := fun i X => G (n + 2) (L.label i l) (ends (L.arm i) X)) (fun i => ?_)
    fun i => tendsto_const_nhds
  simp only [ends_eq]
  exact (hG.matched _ (by simpa only [ends_eq] using hx i)).pullback ha (spread_tendsto (hw i))

/-- For each width choose the spacing so small that the lattice pairs
give the continuum pairs. It remains to study the pairs of vanishing
physical size along the chosen spacings. Any condition which holds for
all small spacings can be imposed at the same time. -/
theorem Legs.diagonal (hG : IsLimit ν z U a G) (ha : Vanishing a) {L : ℕ → Legs ι}
    {x : ℕ → Config 2 (n + 1)} {y : Config 2 (n + 1)} (hx : Tendsto x atTop (𝓝 y))
    (hi : ∀ᶠ j in atTop, ∀ i, Function.Injective (ends ((L j).arm i) (x j)))
    {w : ℕ → ℕ → ι → Site}
    (hw : ∀ j i, Tendsto (fun k => position (a k) (w j k i)) atTop (𝓝 ((L j).arm i)))
    {P : ℕ → ℕ → Prop} (hP : ∀ j, ∀ᶠ k in atTop, P j k) (l : Fin n → Label)
    (I : List (Fin (n + 1) × Fin 3)) {t : ℝ}
    (h : ∀ κ : ℕ → ℕ, StrictMono κ → (∀ j, P j (κ j)) → ∀ X : ℕ → Fin (n + 1) → Site,
      Tendsto (fun j => position (a (κ j)) ∘ X j) atTop (𝓝 y) →
        Tendsto (fun j => differences (a (κ j)) I
          ((L j).read ν z U (a (κ j)) (w j (κ j)) l) (X j)) atTop (𝓝 t)) :
    Tendsto (fun j => derivatives I ((L j).split G l) (x j)) atTop (𝓝 t) := by
  let F (j k : ℕ) : ℝ := differences (a k) I ((L j).read ν z U (a k) (w j k) l)
    (Scaling.Collision.cell (a k) ∘ x j)
  let D (j : ℕ) : ℝ := derivatives I ((L j).split G l) (x j)
  have hs (j : ℕ) : ∀ᶠ k in atTop, P j k ∧
      ((∀ i, Function.Injective (ends ((L j).arm i) (x j))) →
        dist (F j k) (D j) < 1 / ((j : ℝ) + 1)) := by
    refine (hP j).and ?_
    by_cases hj : ∀ i, Function.Injective (ends ((L j).arm i) (x j))
    · have hm := ((L j).matched hG ha (hw j) l hj).limit I _ (cells ha (x j))
      exact (Metric.tendsto_nhds.mp hm _ (by positivity)).mono fun k hk _ => hk
    · exact .of_forall fun k hk => (hj hk).elim
  obtain ⟨κ, hκ, hk⟩ := extraction_forall_of_eventually hs
  have ha' : Vanishing (a ∘ κ) := ha.comp hκ.tendsto_atTop
  have hF := h κ hκ (fun j => (hk j).1) (fun j => Scaling.Collision.cell (a (κ j)) ∘ x j)
    (Current.Lattice.Bound.tendsto_cell ha' hx)
  have hd : Tendsto (fun j => D j - F j (κ j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hi] with j hj
    rw [← dist_eq_norm, dist_comm]
    exact ((hk j).2 hj).le
  have hs := hd.add hF
  rw [zero_add] at hs
  exact hs.congr fun j => sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
