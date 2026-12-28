module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Mask

/-! The one-step modulus of the two actual magnetic Ward probes.
All constants in front of the geometric cost depend only on the
spin state and the original test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed Selection
open Selection.Observation.Estimate
open Selection.Observation.Estimate renaming weight → testWeight
open Ward.Blur (triple mainProbe referenceProbe probes)
open Ward (potential jointPotential)
open Discrete.Cover (wordRadius)
open Tail (truncate pairWeight)
open Construction.Displacement renaming step → axisStep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a s : Spacing}
    {p : RealTest} {i : Separate.Test} {M r q : ℕ} {h B C : ℝ}

theorem main_modulus (D : Finset Site) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Capacity ν i.f C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : ∀ x, testWeight ν a i.f x ≠ 0 → ∀ k j d,
      (∀ y, |potential a (wordRadius a h) (x k) j d y| ≤ B) ∧
      ∀ y ∉ box M, triple r (potential a (wordRadius a h) (x k) j d) y = 0)
    (v : Fin 3) :
    Probe.modulus ν (mainProbe ν a D i h M r) (axisStep v) ≤
      162 * i.n * C * (box (M + 3)).card * (12 / (2 * (r : ℝ) + 1)) ^ 3 * B := by
  let F (k : Fin i.n) (j d : Fin 3) := ∑ y ∈ box M, signed D
    (mask (samples ν a i.f) k
      (fun z => triple r (potential a (wordRadius a h) z j d) y)) i.l ν j d y
  have he (k j d) : Probe.Bound ν (Difference.step v)
      (columnCost M r C B + columnCost M r C B) (F k j d) := by
    let U (z : Site) := potential a (wordRadius a h) z j d
    let W (y : Site) (_ : Unit) :=
      mask (samples ν a i.f) k (fun z => triple r (U z) y)
    have ht (y) : (fun σ => ∑ t ∈ ({()} : Finset Unit), packet D (W y t) i.l σ) =
        piece D i.l (coefficient r (testWeight ν a i.f) (fun x => U (x k))) y := by
      simp only [Finset.sum_singleton]
      exact packet_mask ν a D r i.l i.f k U y
    simpa only [Finset.sum_singleton] using
      signed_bound D i.l {()} W hν hc hC (a := a) (A := fun x => U (x k))
        (w := testWeight ν a i.f) (fun _ => le_rfl) hB (fun x hx => hA x hx k j d)
        ht j d v
  have ht := Probe.Bound.sum Finset.univ _ fun k =>
    Probe.Bound.sum Finset.univ _ fun j => Probe.Bound.sum Finset.univ _ (he k j)
  refine ht.modulus.trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, columnCost]
  ring

theorem reference_modulus (D : Finset Site) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Capacity ν (fun _ : Fin 2 => p) C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA : ∀ x, pairWeight ν a s p q x ≠ 0 → ∀ j d,
      (∀ y, |jointPotential a h x j d y| ≤ B) ∧
      ∀ y ∉ box M, triple r (jointPotential a h x j d) y = 0)
    (v : Fin 3) :
    Probe.modulus ν (referenceProbe ν a D s p q h M r) (axisStep v) ≤
      162 * C * (box (M + 3)).card * (12 / (2 * (r : ℝ) + 1)) ^ 3 * B := by
  let U (j d : Fin 3) (x : Fin 2 → Site) := jointPotential a h x j d
  let W j d y z := pinned (samples ν a (fun _ => truncate s p))
    (fun x => Contact.retained q x * triple r (U j d x) y) z
  have he (j d) := signed_bound D (fun _ => 0) D (W j d) hν hc hC
    (pairWeight_bound ν a s p q) hB (A := U j d) (fun x hx => hA x hx j d)
    (packet_pinned ν a D r s p q _ (U j d)) j d v
  have ht := Probe.Bound.sum Finset.univ _ fun j =>
    Probe.Bound.sum Finset.univ _ (he j)
  refine ht.modulus.trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, columnCost]
  ring

theorem modulus (hν : IsFreeBoundaryState betaChi ν) (p : RealTest)
    (i : Separate.Test) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : Spacing) (D : Finset Site) (s : Spacing) (q : ℕ)
      (h : ℝ) (M r : ℕ) (B : ℝ), 0 ≤ B →
      (∀ x, testWeight ν a i.f x ≠ 0 → ∀ k j d,
        (∀ y, |potential a (wordRadius a h) (x k) j d y| ≤ B) ∧
        ∀ y ∉ box M, triple r (potential a (wordRadius a h) (x k) j d) y = 0) →
      (∀ x, pairWeight ν a s p q x ≠ 0 → ∀ j d,
        (∀ y, |jointPotential a h x j d y| ≤ B) ∧
        ∀ y ∉ box M, triple r (jointPotential a h x j d) y = 0) →
      ∀ P ∈ probes ν a D p i s q h M r, ∀ j,
        Probe.modulus ν P (axisStep j) ≤
          K * (box (M + 3)).card * (12 / (2 * (r : ℝ) + 1)) ^ 3 * B := by
  obtain ⟨C, hC, hc⟩ := capacity hν i.f
  obtain ⟨E, hE, he⟩ := capacity hν (fun _ : Fin 2 => p)
  refine ⟨162 * i.n * C + 162 * E, by positivity, ?_⟩
  intro a D s q h M r B hB h₁ h₂ P hP j
  simp only [probes, Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rw [add_mul, add_mul, add_mul]
  rcases hP with rfl | rfl
  · exact (main_modulus D hν hc hC hB h₁ j).trans (le_add_of_nonneg_right (by positivity))
  · exact (reference_modulus D hν he hE hB h₂ j).trans (le_add_of_nonneg_left (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
