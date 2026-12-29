module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Legs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Value

/-!
# From local replacement to the splitting of a limit kernel

Suppose that the lattice pairs, read from a nearby center, differ from
one fixed insertion by a negligible error along every fast choice of the
spacing. Then the continuum pairs at vanishing width converge to the
kernel with this insertion, together with all position derivatives and
along moving points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Multiple.Expansion.Compact (differences_add)
open Joint.Compact (Tame Negligible insertion latticeCorrelation_word)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ} {ι : Type} [Fintype ι]

/-- Every label is a tame insertion along every vanishing sequence. -/
def TameLabels (z : Spacing → Spacing) (U : LocalTensor) : Prop :=
  ∀ b : ℕ → Spacing, Vanishing b → ∀ l : Label, Tame b fun k => insertion z U (b k) l

theorem negligible_zero (a : ℕ → Spacing) : Negligible a fun _ => 0 :=
  { Tame.zero a with
    vanish := fun _ p _ _ => tendsto_const_nhds.congr fun k =>
      (Current.Lattice.PointSplitting.prediction_zero (p k)).symm }

/-- A fixed shift of all centers commutes with the differences. -/
theorem differences_shift (b : Spacing) (I : List (Fin n × Fin 3))
    (F : (Fin n → Site) → ℝ) (c x : Fin n → Site) :
    differences b I (fun y => F (y + c)) x = differences b I F (x + c) := by
  induction I generalizing x with
  | nil => rfl
  | cons p I ih =>
    change (differences b I (fun y => F (y + c)) (x + Pi.single p.1 (Pi.single p.2 1)) -
      differences b I (fun y => F (y + c)) x) / b.val =
        (differences b I F (x + c + Pi.single p.1 (Pi.single p.2 1)) -
          differences b I F (x + c)) / b.val
    rw [ih, ih, add_right_comm]

/-- A word with an arbitrary local observable in the first slot. -/
def front (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (X : Observable)
    (l : Fin n → Label) : Fin (n + 1) → Observable :=
  Fin.cons X fun i => insertion z U b (l i)

theorem front_insertion (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (q : Label)
    (l : Fin n → Label) : front z U b (insertion z U b q) l =
      fun i => insertion z U b ((Fin.cons q l : Fin (n + 1) → Label) i) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- Replace the first slot when it differs from a label by a negligible
error. All differences of the word have the limit of that label. -/
theorem IsLimit.replace (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (ht : TameLabels z U) {X : ℕ → Observable} {q : Label}
    (hX : Negligible a fun k => X k - insertion z U (a k) q) (l : Fin n → Label)
    (I : List (Fin (n + 1) × Fin 3)) {x : ℕ → Fin (n + 1) → Site} {y : Config 2 (n + 1)}
    (hy : Function.Injective y) (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => differences (a k) I
      (Stress.Fixed.Construction.Transfer.productWord ν (front z U (a k) (X k) l)) (x k)) atTop
      (𝓝 (derivatives I (G (n + 1) (Fin.cons q l)) y)) := by
  have hY (i : Fin (n + 1)) :
      Tame a fun k => front z U (a k) (insertion z U (a k) q) l i := by
    simp only [front_insertion]
    exact ht a ha _
  have hd (i : Fin (n + 1)) : Negligible a fun k => front z U (a k) (X k) l i -
      front z U (a k) (insertion z U (a k) q) l i := by
    refine Fin.cases hX (fun i => ?_) i
    simp only [front, Fin.cons_succ, sub_self]
    exact negligible_zero a
  have h₁ := Joint.Compact.replace hν ha (fun i => (hY i).of_sub (hd i)) hY hd I x y hy hx
  have h₂ := (hG.matched (Fin.cons q l) hy).limit I x hx
  have h := h₁.add h₂
  rw [Pi.zero_apply, mul_zero, zero_add] at h
  refine h.congr fun k => ?_
  rw [← differences_add]
  refine congrArg (fun F => differences (a k) I F (x k)) (funext fun u => ?_)
  simp only [latticeCorrelation_word, front_insertion, sub_add_cancel]

/-- The main reduction. At step j the pairs have the data L j, and at the
spacing number k they are the local observable X j k at a center shifted
by s j k. -/
theorem Legs.transfer (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (ht : TameLabels z U) {L : ℕ → Legs ι}
    {x : ℕ → Config 2 (n + 1)} {y : Config 2 (n + 1)} (hy : Function.Injective y)
    (hx : Tendsto x atTop (𝓝 y))
    (hi : ∀ᶠ j in atTop, ∀ i, Function.Injective (ends ((L j).arm i) (x j)))
    {w : ℕ → ℕ → ι → Site}
    (hw : ∀ j i, Tendsto (fun k => position (a k) (w j k i)) atTop (𝓝 ((L j).arm i)))
    {P : ℕ → ℕ → Prop} (hP : ∀ j, ∀ᶠ k in atTop, P j k) (l : Fin n → Label)
    {X : ℕ → ℕ → Observable} {s : ℕ → ℕ → Site} {q : Label}
    (hr : ∀ j k u, (L j).read ν z U (a k) (w j k) l u =
      Stress.Fixed.Construction.Transfer.productWord ν (front z U (a k) (X j k) l)
        (u + Pi.single 0 (s j k)))
    (hX : ∀ κ : ℕ → ℕ, StrictMono κ → (∀ j, P j (κ j)) →
      Negligible (a ∘ κ) (fun j => X j (κ j) - insertion z U (a (κ j)) q) ∧
        Tendsto (fun j => position (a (κ j)) (s j (κ j))) atTop (𝓝 0))
    (I : List (Fin (n + 1) × Fin 3)) :
    Tendsto (fun j => derivatives I ((L j).split G l) (x j)) atTop
      (𝓝 (derivatives I (G (n + 1) (Fin.cons q l)) y)) := by
  refine Legs.diagonal hG ha hx hi hw hP l I fun κ hκ hk X' hX' => ?_
  obtain ⟨hn, hs⟩ := hX κ hκ hk
  have hc : Tendsto (fun j => position (a (κ j)) ∘ (X' j + Pi.single 0 (s j (κ j)))) atTop
      (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h₀ := tendsto_pi_nhds.mp hX' i
    refine Fin.cases (fun h₀ => ?_) (fun i h₀ => ?_) i h₀
    · have h := h₀.add hs
      rw [add_zero] at h
      refine h.congr fun j => ?_
      funext m
      simp [position, mul_add]
    · refine h₀.congr fun j => ?_
      simp [Function.comp_apply]
  have h := (hG.along hκ.tendsto_atTop).replace (ha.comp hκ.tendsto_atTop) hν ht hn l I hy hc
  refine h.congr fun j => ?_
  rw [Function.comp_apply, ← differences_shift]
  exact congrArg (fun F => differences (a (κ j)) I F (X' j)) (funext fun u => (hr j (κ j) u).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
