module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Accurate

/-! # Joint estimates on the one-row and two-row paths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation


open Critical NonGaussian

namespace Layout

variable {I : Type} {P : Plan} {S : Layout I} {N M : ℝ} {L j : ℕ}


structure Regular (S : Layout I) (P : Plan) (L : ℕ) [Fintype I] : Prop where
  signal : ∀ u, Flow.Modest P.law L ((P.tuned (S.template u)).signal (S.entry u))
  first : ∀ u a, Flow.Modest P.law L ((P.tuned (S.template u)).first (S.entry u) a)
  second : ∀ u a b, Flow.Modest P.law L ((P.tuned (S.template u)).second (S.entry u) a b)
  path : ∀ u b t, t ∈ Set.Icc (0 : ℝ) 1 →
    Flow.Moderate ((P.tuned (S.template u)).signalPath (S.entry u) b) L t
  moving : ∀ u a b t, t ∈ Set.Icc (0 : ℝ) 1 →
    Flow.Moderate ((P.tuned (S.template u)).firstPath (S.entry u) a b) L t
  compare : ∀ a t, t ∈ Set.Icc (0 : ℝ) 1 → Report.Comparison P.law
    (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val t)
    (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val 0) L

variable [Fintype I]

def Once (S : Layout I) (P : Plan) (L : ℕ) : Prop :=
  ∀ i a t, t ∈ Set.Icc (0 : ℝ) 1 → (S.shift i a t).Regular P L

structure Admissible (S : Layout I) (P : Plan) (L : ℕ) : Prop where
  base : S.Regular P L
  once : S.Once P L
  twice : ∀ i a t, t ∈ Set.Icc (0 : ℝ) 1 → (S.shift i a t).Once P L

theorem regular_of_ready (h : P.Ready N M L) (hs : S.Fits P M j)
    (hj : j ≤ 2) (ht : ∀ u, S.template u = none)
    (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) : S.Regular P L := by
  constructor
  · intro u
    rw [ht]
    exact h.signal_modest (hs u)
  · intro u a
    rw [ht]
    exact h.first_modest (hs u) (by omega) a
  · intro u a b
    rw [ht]
    exact h.second_modest (hs u) (by omega) a b
  · intro u b t hu
    rw [ht]
    exact h.signal_moderate (hs u) hj b hu
  · intro u a b t hu
    rw [ht]
    exact h.first_moderate (hs u) hj a b hu
  intro a t hu
  have he (r : ℝ) : (fun u => ((P.tuned (S.template u)).signalPath (S.entry u) a).val r) =
      fun u => (P.signalPath (S.entry u) a).val r := by
    funext u
    rw [ht]
    rfl
  rw [he t, he 0]
  exact h.comparison (S := S.entry) (fun i => (hs i).mono hj) hm a hu

theorem admissible (h : P.Ready N M L) (hs : S.Fits P M 0)
    (ht : ∀ u, S.template u = none) (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ L) :
    S.Admissible P L where
  base := regular_of_ready h hs (by decide) ht hm
  once i a _ ha := regular_of_ready h (hs.shift i a ha) (by decide) ht hm
  twice i a _ ha k b _ hb :=
    regular_of_ready h ((hs.shift i a ha).shift k b hb) (by decide) ht hm

theorem path_moderate (h : S.Regular P L)
    (i : I) (b : Label) : Flow.Primed (S.path P i b) L := by
  intro t ht u
  rw [path]
  split
  · exact h.path u b t ht
  exact Plan.still_moderate (P := P) _ t (h.signal u)

theorem moving_moderate (h : S.Regular P L)
    (i : I) (a b : Label) : Flow.Primed (S.moving P i a b) L := by
  intro t ht u
  rw [moving]
  split
  · exact h.moving u a b t ht
  exact Plan.still_moderate (P := P) _ t (h.first u a)

theorem rowVelocity_moderate (h : S.Regular P L)
    (i : I) (b : Label) : Flow.Primed (S.rowVelocity P i b) L := by
  intro t _ u
  rw [rowVelocity]
  split
  · exact Plan.still_moderate (P := P) _ t (h.first u b)
  exact Plan.still_moderate (P := P) _ t (Flow.Modest.zero _ _)

theorem rowRate_moderate (h : S.Regular P L)
    (i : I) (a b : Label) : Flow.Primed (S.rowRate P i a b) L := by
  intro t _ u
  rw [rowRate]
  split
  · exact Plan.still_moderate (P := P) _ t (h.second u a b)
  exact Plan.still_moderate (P := P) _ t (Flow.Modest.zero _ _)

theorem row_valid (h : S.Regular P L) (hu : S.Once P L)
    (i : I) (a b : Label) : (S.row P i a b).Valid L where
  sensors := path_moderate h i b
  velocity := moving_moderate h i a b
  common x hx t ht u := (hu i b x hx).path u a t ht
  comparison x hx t ht := (hu i b x hx).compare a t ht

theorem column_valid (h : S.Admissible P L)
    (i k : I) (hik : i ≠ k) (a b c : Label) : (S.column P i k hik a b c).Valid L where
  inner x hx := row_valid (h.once k c x hx) (h.twice k c x hx) i a b
  sensors := path_moderate h.base k c
  common := moving_moderate h.base k a c
  row := rowVelocity_moderate h.base i b
  cross := rowRate_moderate h.base i a b
  independent u := by
    by_cases hu : u.1 = i
    · simp only [column, rowVelocity, rowRate, path, moving, hu, hik, ↓reduceIte]
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, Or.inr ⟨fun _ => rfl, fun _ => rfl⟩⟩
    simp only [column, rowVelocity, rowRate, hu, ↓reduceIte]
    exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, Or.inl fun _ => ⟨rfl, rfl⟩⟩

variable {x : I → Point 2} {T : I × Fin 2 → Observable} {V : I → Label → Fin 2 → Observable}
    {w : WindowData x T V} {U : Acceleration w}

/-- Agreement at the original pose, with the local mesh factors
already included in the two ordered velocity slots. -/
structure Realizes (S : Layout I) (P : Plan) (U : Acceleration w) : Prop where
  signal : ∀ u, (P.tuned (S.template u)).signal (S.entry u) = T u
  first : ∀ u a, (P.tuned (S.template u)).first (S.entry u) a = Flow.full w a u
  second : ∀ u a b, (P.tuned (S.template u)).second (S.entry u) a b = ⇑(U.change u.1 a b u.2)

namespace Realizes

variable (hr : S.Realizes P U)

include hr

omit [Fintype I] in
theorem rowVelocity_eq (i : I) (b : Label) (u : I × Fin 2) :
    (S.rowVelocity P i b u).val 0 = Flow.single w i b u := by
  rw [rowVelocity, Flow.single]
  split
  · rename_i hu
    change (P.tuned (S.template u)).first (S.entry u) b = _
    rw [hr.first, Flow.full, hu]
  rfl

omit [Fintype I] in
theorem rowRate_eq (i : I) (a b : Label) (u : I × Fin 2) :
    (S.rowRate P i a b u).val 0 = Flow.mixed U i a b u := by
  rw [rowRate, Flow.mixed]
  split
  · rename_i hu
    change (P.tuned (S.template u)).second (S.entry u) a b = _
    rw [hr.second, hu]
  rfl

omit [Fintype I] in
theorem row_fits (i : I) (a b : Label) : Flow.FitsRow (S.row P i a b) U i a b where
  position := funext fun u => (S.path_zero P i b u).trans (hr.signal u)
  commonSpeed := funext fun u => (S.moving_zero P i a b u).trans (hr.first u a)
  localSpeed := funext fun u => (S.path_vel P i b u).trans (hr.rowVelocity_eq i b u)
  change := funext fun u => (S.moving_vel P i a b u).trans (hr.rowRate_eq i a b u)

omit [Fintype I] in
theorem column_fits (i k : I) (hik : i ≠ k) (a b c : Label) :
    Flow.FitsColumn (S.column P i k hik a b c) U i k a b c where
  position := funext fun u => (S.path_zero P k c u).trans (hr.signal u)
  commonSpeed := funext fun u => (S.moving_zero P k a c u).trans (hr.first u a)
  inner := funext fun u => hr.rowVelocity_eq i b u
  innerRate := funext fun u => hr.rowRate_eq i a b u
  outer := funext fun u => (S.path_vel P k c u).trans (hr.rowVelocity_eq k c u)
  outerRate := funext fun u => (S.moving_vel P k a c u).trans (hr.rowRate_eq k a c u)

theorem central (h : S.Admissible P L) : Central U P.law L := by
  intro y hy
  exact ⟨fun i a b => (hr.row_fits i a b).bound (row_valid h.base h.once i a b) hy,
    fun i k hik a b c => (hr.column_fits i k hik a b c).bound
      (column_valid h i k hik a b c) hy⟩

end Realizes

end Layout

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
