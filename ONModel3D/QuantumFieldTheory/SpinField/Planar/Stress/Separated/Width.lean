module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-!
# Simultaneous reduction of varying calibrated widths

An order-preserving extraction makes every calibrated width monotone.
Each such width then stabilizes or diverges. In the second case its
reading differs from a growing-width reading by a factor tending to one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

/-- Reference and growing widths, together with constant calibrated widths. -/
def BasicWidth : Width → Prop
  | .reference | .growing _ => True
  | .calibrated R => ∃ m, ∀ k, R k = m

private def calibratedSize : Width → ℕ → ℕ+
  | .reference | .growing _ => fun _ => 1
  | .calibrated R => R

private theorem dichotomy {R : ℕ → ℕ+} (hR : Monotone R) :
    ∀ᶠ j : ℕ in atTop, Tendsto R atTop atTop ∨ ∀ k ≥ j, R k = R j := by
  by_cases h : Tendsto R atTop atTop
  · exact Eventually.of_forall fun _ => Or.inl h
  rw [hR.tendsto_atTop_atTop_iff] at h
  push Not at h
  obtain ⟨b, hb⟩ := h
  let f := fun k => (R k).val
  have hbd : BddAbove (Set.range f) := by
    refine ⟨b.val, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hb j).le
  obtain ⟨N, hn⟩ := Nat.sSup_mem (Set.range_nonempty f) hbd
  filter_upwards [eventually_ge_atTop N] with j hj
  refine Or.inr fun k hk => le_antisymm ?_ (hR hk)
  apply le_trans _ (hR hj)
  change f k ≤ f N
  exact hn.symm ▸ le_csSup hbd (Set.mem_range_self k)

/-- A common extraction is possible even if all the width prescriptions
vary independently and none is monotone before extraction. -/
private theorem width_dichotomy {ι : Type} [Finite ι] (R : ι → ℕ → ℕ+) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i,
      Tendsto (R i ∘ ψ) atTop atTop ∨ ∃ m, ∀ k, R i (ψ k) = m := by
  obtain ⟨g, hg⟩ := wellQuasiOrdered_le.exists_monotone_subseq (fun k i => R i k)
  have hall : ∀ᶠ j : ℕ in atTop, ∀ i,
      Tendsto (R i ∘ g) atTop atTop ∨ ∀ k ≥ j, R i (g k) = R i (g j) :=
    eventually_all.mpr fun i => dichotomy (fun _ _ h => hg _ _ h i)
  obtain ⟨N, hN⟩ := hall.exists
  refine ⟨fun k => g (k + N), g.strictMono.comp (strictMono_id.add_const N), fun i => ?_⟩
  rcases hN i with hi | hi
  · exact Or.inl (hi.comp (tendsto_add_atTop_nat N))
  · exact Or.inr ⟨R i (g N), fun k => hi (k + N) (Nat.le_add_left N k)⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {a : ℕ → Spacing}

/-- At diverging widths the inverse coefficient prescription equals the
growing prescription times a scalar tending to one. -/
theorem calibrated_as_growing (hD : Calibrated ν Δ B z D) (c : Part)
    {R : ℕ → ℕ+} (hR : Tendsto R atTop atTop) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 1) ∧ ∀ k A,
      readPart Δ B z D (a k) k A c (.calibrated R) =
        r k • readPart Δ B z D (a k) k A c (.growing R) := by
  obtain ⟨_, _, h⟩ := hD
  let u := fun m => D.coefficient c (template Δ B z m (polarization c))
  refine ⟨fun k => (u (R k) * D.factor c (R k).val)⁻¹, ?_, ?_⟩
  · simpa only [inv_one, Function.comp_def] using!
      (((h c).2.2.2.2.2.1.comp hR).inv₀ one_ne_zero)
  · intro k A
    have hn := ((h c).1 (R k).val).ne'
    simp only [readPart, u, mul_inv]
    rw [smul_comm _ (multiplier D (a k) c), ← mul_smul _ (D.factor c (R k).val),
      inv_mul_cancel_right₀ hn]

private theorem reduce_width (hD : Calibrated ν Δ B z D) (c : Part) {W : Width}
    (hW : Fits D a W) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hd : Tendsto (calibratedSize W ∘ φ) atTop atTop ∨
      ∃ m, ∀ k, calibratedSize W (φ k) = m) :
    ∃ (V : Width) (r : ℕ → ℝ),
      Fits D (a ∘ φ) V ∧ BasicWidth V ∧ Tendsto r atTop (𝓝 1) ∧ ∀ k A,
      readPart Δ B z D (a (φ k)) (φ k) A c W =
        r k • readPart Δ B z D (a (φ k)) k A c V := by
  cases W with
  | reference =>
    exact ⟨.reference, fun _ => 1, trivial, trivial, tendsto_const_nhds,
      fun _ _ => (one_smul ℝ _).symm⟩
  | growing R =>
    exact ⟨.growing (R ∘ φ), fun _ => 1, ⟨hW.1.comp hφ, hW.2.comp hφ⟩,
      trivial, tendsto_const_nhds, fun _ _ => (one_smul ℝ _).symm⟩
  | calibrated R =>
    rcases hd with hr | hr
    · obtain ⟨r, ht, he⟩ :=
        calibrated_as_growing (a := a ∘ φ) (R := R ∘ φ) hD c hr
      exact ⟨.growing (R ∘ φ), r, ⟨hr, hW.2.comp hφ⟩, trivial, ht, he⟩
    · exact ⟨.calibrated (R ∘ φ), fun _ => 1,
        ⟨hφ.eventually hW.1, hW.2.comp hφ⟩, hr, tendsto_const_nhds,
        fun _ _ => (one_smul ℝ _).symm⟩

/-- On a common subsequence all the readings can be expressed using only
basic widths. The scalar in each cubic part is independent of the centers,
the polarizations, and the configuration. -/
theorem exists_width_subseq {ι : Type} [Finite ι] (hD : Calibrated ν Δ B z D)
    (W : ι → Part → Width) (hW : ∀ i c, Fits D a (W i c)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (V : ι → Part → Width) (r : ι → Part → ℕ → ℝ),
      (∀ i c, Fits D (a ∘ φ ∘ ψ) (V i c)) ∧ (∀ i c, BasicWidth (V i c)) ∧
      (∀ i c, Tendsto (r i c) atTop (𝓝 1)) ∧ ∀ i c k A,
        readPart Δ B z D (a (φ (ψ k))) (φ (ψ k)) A c (W i c) =
          r i c k • readPart Δ B z D (a (φ (ψ k))) k A c (V i c) := by
  let : Finite Part := Finite.of_surjective
    (fun b : Bool => if b then Part.shear else Part.diagonal)
    (by
      rintro (_ | _)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩)
  obtain ⟨ψ, hψ, hd⟩ := width_dichotomy
    (fun ic : ι × Part => calibratedSize (W ic.1 ic.2) ∘ φ)
  choose V r hf hb ht he using fun i c =>
    reduce_width hD c (hW i c) (hφ.comp hψ.tendsto_atTop) (hd (i, c))
  exact ⟨ψ, hψ, V, r, hf, hb, ht, he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
