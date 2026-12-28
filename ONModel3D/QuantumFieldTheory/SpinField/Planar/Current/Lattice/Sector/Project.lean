module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Class

/-!
# Magnetic polynomials in the larger class

A magnetic word is kept if its total degree is even and is removed
otherwise. The projection contracts the sixth moment on a free cube, so
the noisy report of one box gives polynomial tests in this class.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open Displacement.Fold (Word word count polynomial skew M flip_skew flip_smul field_reflect)
open Displacement.Report (Approximation SingleBox wall wall_test)
open Displacement.Report.Projection (turn)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s n m : ℕ}

/-- The part which is even under the common change of sign. -/
def keep (X : Observable) : Observable := (1 / 2 : ℝ) • (X + X ∘ negate)

/-- The projection to the class with a tangential mirror. -/
def project (X : Observable) : Observable := (1 / 2 : ℝ) • skew (keep X)

theorem keep_negate (X : Observable) (σ : SpinConfiguration 2) :
    keep X (negate σ) = keep X σ := by
  change 1 / 2 * (X (negate σ) + X (negate (negate σ))) = 1 / 2 * (X σ + X (negate σ))
  rw [negate_twice, add_comm]

theorem keep_fixed (h : ∀ σ, X (negate σ) = X σ) : keep X = X := by
  funext σ
  simp only [keep, Pi.smul_apply, Pi.add_apply, Function.comp_apply, h, smul_eq_mul]
  ring

theorem project_fixed (h : Test r X (single 0)) : project X = X := by
  rw [project, keep_fixed (Test.negate h)]
  funext σ
  change (1 / 2 : ℝ) * (X σ - X (σ ∘ M)) = _
  rw [show X (σ ∘ M) = -X σ from h.odd σ]
  ring

theorem keep_smul (a : ℝ) (X : Observable) : keep (a • X) = a • keep X := by
  funext σ
  simp only [keep, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
  ring

theorem keep_sum {ι : Type*} (s : Finset ι) (f : ι → Observable) :
    keep (∑ i ∈ s, f i) = ∑ i ∈ s, keep (f i) := by
  funext σ
  simp only [keep, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
    Finset.sum_apply, ← Finset.mul_sum, Finset.sum_add_distrib]

theorem project_smul (a : ℝ) (X : Observable) : project (a • X) = a • project X := by
  rw [project, project, keep_smul, skew, skew, flip_smul, ← smul_sub, smul_comm]

theorem project_sum {ι : Type*} (s : Finset ι) (f : ι → Observable) :
    project (∑ i ∈ s, f i) = ∑ i ∈ s, project (f i) := by
  simp only [project, keep_sum, skew, Displacement.Fold.flip_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]

theorem project_sub (X Y : Observable) : project (X - Y) = project X - project Y := by
  funext σ
  simp only [project, skew, Displacement.Fold.flip, keep, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

theorem word_negate (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ)
    (σ : SpinConfiguration 2) :
    word r i w (negate σ) = (-1 : ℝ) ^ (count i 0 + count i 1) * word r i w σ := by
  change word r i w (rotateConfig (Fold.reflect 1) (rotateConfig (Fold.reflect 0) σ)) = _
  rw [Fold.word_reflect, Fold.word_reflect, ← mul_assoc, ← pow_add, add_comm]

theorem keep_word (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ) :
    keep (word r i w) = if Even (count i 0 + count i 1) then word r i w else 0 := by
  funext σ
  simp only [keep, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply, word_negate]
  by_cases h : Even (count i 0 + count i 1)
  · rw [ite_eq_left h, h.neg_one_pow]
    ring
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow, Pi.zero_apply]
    ring

theorem keep_mem (hX : X ∈ polynomial ν n r) : keep X ∈ polynomial ν n r := by
  obtain ⟨k, hk, a, Z, ha, hZ, rfl⟩ := hX
  have hf (i : Fin k) : ∃ b : ℝ, |b| ≤ 1 ∧ keep (Z i) = b • Z i := by
    obtain ⟨l, _, c, w, _, he⟩ := hZ i
    change Z i = word (3 * r) c w at he
    rw [he, keep_word]
    split
    · exact ⟨1, by norm_num, (one_smul ℝ _).symm⟩
    · exact ⟨0, by norm_num, (zero_smul ℝ _).symm⟩
  choose b hb he using hf
  refine ⟨k, hk, fun i => a i * b i, Z, fun i => ?_, hZ, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb i)).trans (ha i)
  · simp only [keep_sum, keep_smul, he, smul_smul]

theorem project_mem (hX : X ∈ polynomial ν n r) : project X ∈ polynomial ν (n + n) r := by
  have ha := keep_mem hX
  have hb := Report.Expansion.smul (Report.Projection.flip_mem ha)
    (by norm_num : |(-1 : ℝ)| ≤ 1)
  rw [neg_one_smul] at hb
  rw [project, skew, sub_eq_add_neg]
  exact Report.Expansion.smul (Report.Expansion.add ha hb) (by norm_num)

theorem project_test (hX : X ∈ polynomial ν n r) : Test (3 * r) (project X) (single 0) := by
  have hp := project_mem hX
  refine test_single (Report.Expansion.bounded hp) (Report.Expansion.properties hp).2 ?_ ?_
  · intro σ
    simp only [project, Pi.smul_apply, skew, Pi.sub_apply, Displacement.Fold.flip]
    rw [negate_comp, keep_negate, keep_negate]
  · intro σ
    change Displacement.Fold.flip (project X) σ = _
    rw [project, flip_smul, flip_skew, smul_neg]
    rfl

theorem project_moment (hb : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    moment r (project X) ≤ moment r X := by
  have h₁ := Report.Projection.rotate_bounded 1 hb
  have hc : IsBoundedObservable (X ∘ negate) := Report.Projection.rotate_bounded 0 h₁
  have hs' : DependsOn (X ∘ turn 1) (box r : Set Site) := by
    intro σ τ h
    exact hs fun x hx =>
      congrArg (StatisticalMechanics.PhaseDiagram.rotatePoint _) (h x hx)
  have he : moment r (X ∘ negate) = moment r X :=
    (Report.Projection.rotate_moment 0 h₁ hs').trans (Report.Projection.rotate_moment 1 hb hs)
  have hk : IsBoundedObservable (keep X) := (hb.add hc).smul _
  refine (Report.Projection.skew_moment r hk).trans (Report.half_le hb hc hk ?_ he)
  intro σ
  rw [keep, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (by norm_num)

/-- The report of one box approximates the larger class. -/
theorem approximation (hs : SingleBox ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) : Approximation (single 0) (polynomial ν) := by
  intro d hd
  obtain ⟨n, hn⟩ := hs.raw hν ht (pow_pos hd 6)
  refine ⟨n + n, ?_⟩
  filter_upwards [hn, eventually_ge_atTop 1] with r h hr X hX hb
  obtain ⟨Y, hY, he⟩ := h X hX.bounded.1 hX.support hb
  refine ⟨project Y, project_mem hY, project_test hY, ?_⟩
  have hw := wall_test hX (by omega : 0 < 2 * r) (by omega)
  have hsup : DependsOn (wall (2 * r) X) (box (3 * r) : Set Site) :=
    dependsOn_box_mono (by omega) hw.support
  have hf : DependsOn (wall (2 * r) X - Y) (box (3 * r) : Set Site) := by
    intro σ τ h
    simp only [Pi.sub_apply, hsup h, (Report.Expansion.properties hY).2 h]
  have hp := project_moment (hw.bounded.sub (Report.Expansion.bounded hY)) hf
  rw [project_sub, project_fixed hw] at hp
  exact hp.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
