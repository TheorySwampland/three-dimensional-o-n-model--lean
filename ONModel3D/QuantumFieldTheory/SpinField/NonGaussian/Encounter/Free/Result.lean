module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free.Window

/-! The second moment estimate of `large-charge/encounter.md` (3).
All pairing and marking inputs are supplied by the finite free graph.
After the free limit the conclusion holds at every regular radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Free
open Bridge.Orientation (four)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
  {m R : ℕ} {ε C : ℝ}

theorem Free.Family.visit_le (f : Family β Λ R) (hν : IsFreeBoundaryState β ν)
    (x : Site) (hx : x ∈ box R) : f.window ν (visit x) ≤ Charge.fusion ν R x ^ 2 := by
  have he (a c : Site) (ha : a ∈ box R) (hc : c ∈ box R) :
      Graph.coefficient (graph β Λ) (four (f.site a) (f.site c) (f.site x) (f.site x)) ≤
        Bridge.fourPoint ν a c x x := by
    have h := four_le hν (f.site a) (f.site c) (f.site x) (f.site x)
    rwa [f.atBox a ha, f.atBox c hc, f.atBox x hx] at h
  have hn : 0 ≤ rawFusion (XY.freeLaw β Λ) R x := by
    rw [← f.raw_eq x hx]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => coefficient_nonneg _
  have hl : rawFusion (XY.freeLaw β Λ) R x ≤ rawFusion ν R x := by
    rw [← f.raw_eq x hx]
    exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => he a c ha hc
  rw [fusion_eq_div hν, div_pow]
  exact (f.point ν x hx).2.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hl 2) (sq_nonneg _))

private theorem normalize (hν : IsFreeBoundaryState β ν) (R : ℕ)
    {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    ((box R).card:ℝ)^4 * (b*x^2) / Charge.variance ν R^2 ≤
      64*b*(x / Dipole.magnetic ν R)^2 := by
  have hv := Charge.variance_pos hν R
  have hx := Threshold.boxSum_pos hν R
  have hd : 0 < ((box R).card:ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have hp := pow_le_pow_left₀ (by positivity) (Dipole.volume_sum_le hν R) 2
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = (((box R).card:ℝ) * boxSum ν R)^2 * (b * (x / Dipole.magnetic ν R)^2) := by
      unfold Dipole.magnetic
      field_simp
    _ ≤ (8 * Charge.variance ν R)^2 * (b * (x / Dipole.magnetic ν R)^2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

theorem marked_free (hν : IsFreeBoundaryState β ν) (m : ℕ) (hm : Odd m) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ R : ℕ, 1 ≤ R → ∀ Λ : Finset Site, box R ⊆ Λ →
      Marked β ν R m A B Λ := by
  obtain ⟨A,hA,hp⟩ := fusion_sq_le hν
  obtain ⟨B,hB,hb⟩ := tuple_bound hν hm
  refine ⟨A,64*B,hA,by positivity,fun R hr Λ hΛ => ?_⟩
  obtain ⟨f⟩ := exists_family (β := β) hΛ
  refine ⟨f.window ν,⟨f.mono ν,fun x hx => (f.visit_le hν x hx).trans (hp R hr x hx),?_⟩,
    f.total ν,f.lower ν⟩
  intro l hl _ t ht
  let X := f.site ∘ t
  have he : t = location Λ ∘ X := funext fun i => (f.atBox _ (ht i)).symm
  rw [he,f.window_apply]
  let Z := B * Dipole.harmonic ν (radius l)^m * Dipole.magnetic ν (radius l)^2
  have hu : fourSum R (fun a b c d => f.reading a b c d (chain l (location Λ ∘ X))) ≤
      ((box R).card:ℝ)^4 * Z := by
    rw [← fourSum_const]
    exact fourSum_mono fun a _ b _ c _ d _ => hb Λ _ _ _ _ _ (f.law a b c d) l hl X
  refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans ?_
  have hh := Dipole.harmonic_pos hν (radius l)
  rw [mul_assoc (64:ℝ) B]
  exact normalize hν R (b := B * Dipole.harmonic ν (radius l)^m)
    (by positivity) (Dipole.magnetic ν (radius l))

theorem encounter_bound (hν : IsFreeBoundaryState β ν)
    (he : 0 < ε) (hc : 1 ≤ C) : Charge.EncounterBound ν ε C :=
  criterion_of_marked hν he hc (fun m hm _ => marked_free hν m hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
