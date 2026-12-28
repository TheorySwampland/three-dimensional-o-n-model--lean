module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Row

/-!
# Point splitting from the growing lattice stencils

At a fixed positive physical width the inserted spins are distinct.
Every sufficiently fine diagonal of those approximations is a growing
schedule. The same argument allows all spectator centers to move.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {D : Calibration} {n : ℕ}

namespace Stencil

variable {t : ℕ → Spacing} {x : ℕ → Point 2} {y : ℕ → Config 2 n}
    {p : Point 2} {q : Config 2 n}

private theorem trial_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration)
    (t : Spacing) (A : Tensor) (c : Part) (x : Point 2)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (R : ℕ → ℕ+) (k : ℕ) :
    let a := ratioMesh t (R k)
    word ν Δ B z D a k
      (Fin.cons (.tensor (component A c) (fun _ => .growing R)) (referenceSlot ∘ l))
      (Fin.cons (site a x) (site a ∘ y)) = trial ν Δ B z D t A c x l y (R k) := by
  dsimp only [trial]
  rw [← word_reindexSlot (fun _ => k) 0, Fin.comp_cons, reindex_reference]
  rfl

theorem trial_limit (hv : BasicValue ν Δ B z D (correlations G))
    (ht : Vanishing t) (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (hd : Function.Injective (Fin.cons p q))
    {A : Tensor} (hA : A.IsSymm) (c : Part) (l : Fin n → Fin 2 ⊕ Tensor)
    (R : ℕ → ℕ+) (hR : Tendsto R atTop atTop) :
    Tendsto (fun k => trial ν Δ B z D (t k) A c (x k) l (y k) (R k)) atTop
      (𝓝 (referenceKernel ν Δ B z D (n+1) (Fin.cons (.inr (component A c)) l)
        (Fin.cons p q))) := by
  let a := fun k => ratioMesh (t k) (R k)
  have ha : Vanishing a := mesh_vanishing ht R
  let s : Fin (n+1) → Slot :=
    Fin.cons (.tensor (component A c) (fun _ => .growing R)) (referenceSlot ∘ l)
  let u : Fin (n+1) → Fin 2 ⊕ Tensor := Fin.cons (.inr (component A c)) l
  let X := fun k => (Fin.cons (site (a k) (x k)) (site (a k) ∘ y k) : Fin (n+1) → Site)
  have hX : Tendsto (fun k => position (a k) ∘ X k) atTop (𝓝 (Fin.cons p q : Config 2 (n+1))) := by
    simpa only [X, position_cons] using tendsto_cons (tendsto_site ha hx) (tendsto_config ha hy)
  have hs : ∀ i, Allowed D a (s i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨component_symm hA c, fun _ => ⟨hR, ?_⟩⟩
      exact ht.congr fun k => (mesh_mul (t k) (R k)).symm
    | succ j =>
      rw [show s j.succ = referenceSlot (l j) by simp [s]]
      exact allowed_referenceSlot _ _ _
  have hw : ∀ i d, BasicWidth (slotWidth (s i) d) := by
    intro i d
    cases i using Fin.cases with
    | zero => trivial
    | succ j => simpa [s] using basicWidth_referenceSlot (l j) d
  have he : ∀ i, continuumLabel (label (s i)) = symmetricLabel (u i) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      change Sum.inr (component A c) = Sum.inr (Splitting.symmetricPart (component A c))
      rw [symmetricPart_of_symm (component_symm hA c)]
    | succ j => simp [s, u, symmetricLabel]
  have hc : ∀ i, coefficient D (s i) = 1 := by
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [s, coefficient_referenceSlot]
  exact (hv.at_slots ha u s hs hw he hc X hd hX).congr fun k =>
    trial_eq ν Δ B z D (t k) A c (x k) l (y k) R k

theorem split_component_limit (hv : BasicValue ν Δ B z D (correlations G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (ht : Vanishing t) (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (hd : Function.Injective (Fin.cons p q))
    {A : Tensor} (hA : A.IsSymm) (c : Part) (l : Fin n → Fin 2 ⊕ Tensor) :
    Tendsto (fun k => splitStress (referenceKernel ν Δ B z D) Δ B
      (Real.sqrt 2 * (t k).val) (component A c) (x k) l (y k)) atTop
      (𝓝 (referenceKernel ν Δ B z D (n+1) (Fin.cons (.inr (component A c)) l)
        (Fin.cons p q))) :=
  diagonal (f := fun k => trial ν Δ B z D (t k) A c (x k) l (y k))
    ((eventually_distinct ht hx hy hd).mono fun _ he => row_limit hv hν hS h hD A c l he)
    (trial_limit hv ht hx hy hd hA c l)

private theorem split_sum (G : ScalarStressKernel 2 (Fin 2)) (hg : IsPolarized G)
    (h : Function.Injective (Fin.cons p q)) (A : Tensor) (l : Fin n → Fin 2 ⊕ Tensor) :
    G (n+1) (Fin.cons (.inr (component A .diagonal)) l) (Fin.cons p q) +
    G (n+1) (Fin.cons (.inr (component A .shear)) l) (Fin.cons p q) =
      G (n+1) (Fin.cons (.inr A) l) (Fin.cons p q) := by
  have hl := (hg _ (Fin.cons (.inr A) l) _ h 0).1
  simp only [Fin.cons_zero, Fin.update_cons_zero] at hl
  have he : component A .diagonal + component A .shear = A := by simp [component]
  exact (hl.map_add (component A .diagonal) (component A .shear)).symm.trans
    (congrArg (fun D : Tensor => G (n+1) (Fin.cons (.inr D) l) (Fin.cons p q)) he)

/-- The positions of both the insertion and all spectators can move on
the way to a configuration of distinct centers. -/
theorem split_limit (hv : BasicValue ν Δ B z D (correlations G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D)
    (ht : Vanishing t) (hx : Tendsto x atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 q))
    (hd : Function.Injective (Fin.cons p q))
    {A : Tensor} (hA : A.IsSymm) (l : Fin n → Fin 2 ⊕ Tensor) :
    Tendsto (fun k => splitStress (referenceKernel ν Δ B z D) Δ B
      (Real.sqrt 2 * (t k).val) A (x k) l (y k)) atTop
      (𝓝 (referenceKernel ν Δ B z D (n+1) (Fin.cons (.inr A) l)
        (Fin.cons p q))) := by
  have ht' := split_component_limit hv hν hS h hD ht hx hy hd hA
  have hu := (ht' .diagonal l).add (ht' .shear l)
  rw [split_sum _ hv.reference.polarized hd A l] at hu
  apply hu.congr
  intro k
  rw [← splitStress_add]
  simp [component]

/-- Write a positive half-width as √2 times a positive coordinate step. -/
theorem exists_coordinate_width {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] 0)) :
    ∃ t : ℕ → Spacing, Vanishing t ∧ ∀ᶠ k in atTop, Real.sqrt 2 * (t k).val = r k := by
  have hp : 0 < Real.sqrt 2 := by positivity
  let t : ℕ → Spacing := fun k =>
    if h : 0 < r k then ⟨r k / Real.sqrt 2, div_pos h hp⟩ else ⟨1, one_pos⟩
  obtain ⟨hl, hh⟩ := tendsto_nhdsWithin_iff.mp hr
  refine ⟨t, ?_, ?_⟩
  · rw [Vanishing]
    have h := hl.div_const (Real.sqrt 2)
    rw [zero_div] at h
    refine h.congr' (hh.mono fun k h' => ?_)
    exact (congrArg Subtype.val (dite_eq_left (show 0 < r k from h') : t k = _)).symm
  · filter_upwards [hh] with k hk
    simp only [t, dite_eq_left (show 0 < r k from hk), mul_div_cancel₀ _ hp.ne']

end Stencil

/-- Recover point splitting, including every mixed spectator word, from
the lattice readings. No separate limit of a continuum shear or a
calibration factor is assumed. -/
theorem BasicValue.splitting (hv : BasicValue ν Δ B z D (correlations G))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hD : Calibrated ν Δ B z D) :
    HasPointSplitting (referenceKernel ν Δ B z D) Δ B := by
  intro n l y x hd A hA
  refine tendsto_iff_seq_tendsto.mpr fun r hr => ?_
  obtain ⟨t, ht, he⟩ := Stencil.exists_coordinate_width hr
  refine (Stencil.split_limit hv hν hS h hD ht tendsto_const_nhds tendsto_const_nhds hd hA l).congr' ?_
  filter_upwards [he] with k hk
  rw [Function.comp_apply, hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
