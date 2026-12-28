module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Magnet.Result

/-!
# The readings at one small spacing

The walls of the cubes are replaced by functions of finitely many readings.
For one spacing this gives a choice of readings for every factor, and the
symmetric function of these readings has a small error and a bounded size.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Scaling.Collision (cell)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Current.Lattice.Identify (sampled)
open Current.Lattice.Unique (flip flip_flip)
open scoped Topology RealInnerProductSpace
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.Displacement.Report (wall)
open Stress.Multiple.Expansion.Window (Block)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : Spacing} {N m : ℕ} {L : Fin m → ℕ} {b : ∀ i, Fin (L i) → Block}
    {q : ∀ i, ∀ j : Fin (L i), (Fin (b i j).n → ℝ) → ℝ} {J : Fin N → ∀ i, Fin (L i)}
    {c : Fin m → Point 2} {e : Equiv.Perm (Fin m)} {r t l C ε d : ℝ} {E Q : Observable}

/-- The sum of products read on the lattice. -/
def lattice (z : Spacing → Spacing) (S : LatticeFamily) (a : Spacing) (b : ∀ i, Fin (L i) → Block)
    (q : ∀ i, ∀ j : Fin (L i), (Fin (b i j).n → ℝ) → ℝ) (J : Fin N → ∀ i, Fin (L i)) : Observable :=
  fun σ => sums b q J fun i j k => sampled z S a σ ((b i j).tests k)

theorem lattice_measurable (hS : IsRawField S) (hq : ∀ i j, Continuous (q i j)) (i : Fin m)
    (j : Fin (L i)) : Measurable fun σ => q i j fun k => sampled z S a σ ((b i j).tests k) :=
  (hq i j).measurable.comp (Measurable.of_eval fun k =>
    (continuous_eval_const ((b i j).tests k)).measurable.comp (Identify.sampled_measurable hS z a))

theorem lattice_bounded (hS : IsRawField S) (hq : ∀ i j, Continuous (q i j))
    (hb : ∀ i j x, |q i j x| ≤ 1) : IsBoundedObservable (lattice z S a b q J) := by
  refine ⟨?_, N, fun _ => sums_bound J hb _⟩
  unfold lattice sums
  exact Finset.measurable_sum _ fun s _ => Finset.measurable_prod _ fun i _ =>
    lattice_measurable hS hq i (J s i)

/-- The symmetric function of all readings is the average with the reflection. -/
theorem symmetric_lattice (hS : IsRawField S) (l : ℝ) (σ : SpinConfiguration 2) :
    symmetric b q J l (fun x => sampled z S a σ ((big b).tests x)) =
      balanced l (lattice z S a b q J) σ := by
  rw [symmetric_eval b q J l fun f => sampled z S a σ f, balanced, lattice, lattice]
  have h (p) : sampled z S a σ (probe b (true, p)) = sampled z S a (turn σ) (probe b (false, p)) :=
    (sampled_turn hS z (probe_flip b false p) σ).symm
  simp only [h]
  rfl

/-- The replacement of the walls, factor by factor. -/
theorem walls_change (hS : IsRawField S) (hq : ∀ i j, Continuous (q i j))
    (hb : ∀ i j x, |q i j x| ≤ 1) {p : Fin m → Site} {n : ℕ} {Y : Fin N → Fin m → Observable}
    (hY : ∀ s i, IsCube (Y s i) n) (hd : 0 ≤ d)
    (h : ∀ s i, (∫ σ, |factor p n Y s i σ - q i (J s i) fun k =>
      sampled z S a σ ((b i (J s i)).tests k)| ^ 2 ∂ν.toMeasure) ≤ d ^ 2) :
    size ν.toMeasure (fun σ => outer p n Y σ - lattice z S a b q J σ) ≤ N * (m * d) := by
  refine table_change (A := fun s i => factor p n Y s i)
    (B := fun s i σ => q i (J s i) fun k => sampled z S a σ ((b i (J s i)).tests k))
    (fun s i => (factor_unit hY s i).measurable) (fun s i => lattice_measurable hS hq i (J s i))
    (fun s i => (factor_unit hY s i).bound) (fun _ i _ => hb i _ _) fun s i => ?_
  refine Real.sqrt_le_iff.mpr ⟨hd, ?_⟩
  simpa only [sq_abs] using h s i

/-- The test region lies outside the double cubes, and so does its reflection. -/
theorem region_outside (ha : 4 * a.val ≤ r) (hc : ∀ i, c (e i) = flip 0 (c i)) {x : Site}
    (hx : position a x ∈ Unique.beyond r t c) :
    x ∈ beyond (fun i => cell a (c i)) (half r a) ∧
      axisReflection 0 0 x ∈ beyond (fun i => cell a (c i)) (half r a) := by
  refine ⟨fun i => outside_cube ha (hx.2 i), fun i => outside_cube ha ?_⟩
  have h := hx.2 (e i)
  rw [hc] at h
  refine h.trans_le ?_
  have h₁ := Layer.flip_norm (position a (axisReflection 0 0 x)) (c i)
  rw [Layer.position_mirror, Unique.flip_flip] at h₁
  rwa [Layer.position_mirror]

theorem clipped_unit (hQ : IsBoundedObservable Q) (hl : 0 < l) :
    IsUnit fun σ => l⁻¹ * Trim.clip l (Q σ) := by
  refine ⟨(Trim.bounded_clip hl.le hQ.1).1.const_mul _, fun σ => ?_⟩
  rw [abs_mul, abs_of_pos (inv_pos.mpr hl), inv_mul_le_iff₀ hl, mul_one]
  exact Trim.clip_bound hl.le _

/-- One spacing: a choice of readings with a small error and a bounded size. -/
theorem exists_choice (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hq : ∀ i j, Continuous (q i j)) (hb : ∀ i j x, |q i j x| ≤ 1)
    (ha : 19 * a.val ≤ r) (hsep : ∀ i j, i ≠ j → 10 * r ≤ ‖c i - c j‖)
    (hc : ∀ i, c (e i) = flip 0 (c i)) (hl : 0 < l) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hQ : IsBoundedObservable Q)
    (hQd : DependsOn Q {x | ∃ i, ‖position a x - c i‖ ≤ r})
    (hQe : ∀ σ, Q (σ ∘ axisReflection 0 0) = Q σ) (hQ₄ : (∫ σ, Q σ ^ 4 ∂ν.toMeasure) ≤ C)
    (hE : ∀ X : Observable, IsBoundedObservable X → DependsOn X {x | position a x 0 ≤ 4 * t} →
      |∫ σ, X σ * (E σ - Q σ) ∂ν.toMeasure| ≤ C * √t * √(∫ σ, X σ ^ 2 ∂ν.toMeasure))
    (hO : ∀ p : Fin m → Site, Spread p (half r a) → ∀ F : Observable, IsUnit F →
      DependsOn F {x | ∃ i, x - p i ∈ box (half r a)} →
        ∃ Y : Fin N → Fin m → Observable, (∀ s i, IsCube (Y s i) (half r a)) ∧
          (∀ Z : Observable, Measurable Z → MemLp Z 2 ν.toMeasure →
            DependsOn Z (beyond p (half r a)) →
              |∫ σ, Z σ * (F σ - outer p (half r a) Y σ) ∂ν.toMeasure| ≤ ε * size ν.toMeasure Z) ∧
          size ν.toMeasure (outer p (half r a) Y) ≤ size ν.toMeasure F + ε)
    (hM : ∀ i, ∀ X : Observable, Measurable X → DependsOn X (box (half r a) : Set Site) →
      (∀ σ, |X σ| ≤ 1) → ∃ j, (∫ σ, |wall (2 * half r a) X
        (QFTInfra.LatticeMaximalCorrelation.translate (cell a (c i)) σ) -
          q i j (fun k => sampled z S a σ ((b i j).tests k))| ^ 2 ∂ν.toMeasure) ≤ d ^ 2) :
    ∃ J : Fin N → ∀ i, Fin (L i),
      (∀ Z : Observable, IsBoundedObservable Z →
        DependsOn Z {x | position a x ∈ Unique.beyond r t c} →
          |∫ σ, Z σ * (E σ - symmetric b q J l fun x => sampled z S a σ ((big b).tests x))
            ∂ν.toMeasure| ≤
            (C * √t + √C / l + l * (ε + N * (m * d))) * √(∫ σ, Z σ ^ 2 ∂ν.toMeasure)) ∧
      √(∫ σ, (symmetric b q J l fun x => sampled z S a σ ((big b).tests x)) ^ 2 ∂ν.toMeasure) ≤
        √(√C) + l * (ε + N * (m * d)) := by
  have ha₀ : 0 < a.val := a.property
  let p : Fin m → Site := fun i => cell a (c i)
  have hp : Spread p (half r a) := fun i j hij => cell_apart ha (hsep i j hij)
  obtain ⟨Y, hY, hVe, hVs⟩ := hO p hp _ (clipped_unit hQ hl) (fun _ _ hh =>
    congrArg (fun u => l⁻¹ * Trim.clip l u) (hQd fun x ⟨i, hi⟩ => hh x ⟨i, inside_cube hi⟩))
  choose J hJ using fun s i => hM i (Y s i) (hY s i).unit.measurable (hY s i).dep (hY s i).unit.bound
  have hV : IsBoundedObservable (outer p (half r a) Y) :=
    ⟨outer_measurable hY, N, outer_bound hY⟩
  have hW : IsBoundedObservable (lattice z S a b q J) := lattice_bounded hS hq hb
  have hVW := walls_change (ν := ν) (p := p) (z := z) (a := a) (J := J) hS hq hb hY hd hJ
  have hreg {x : Site} (hx : position a x ∈ Unique.beyond r t c) :=
    region_outside (by linarith only [ha, ha₀]) hc hx
  refine ⟨J, fun Z hZ hz => ?_, ?_⟩
  · simp only [symmetric_lattice hS]
    exact combined_error hν hQ hQe hQ₄ hl hV hW hVW
      (A := {x | position a x ∈ Unique.beyond r t c}) (B := beyond p (half r a))
      (fun X hX hx => hE X hX fun _ _ hh => hx fun x hx' => hh x hx'.1.le)
      hVe (fun x hx => (hreg hx).1) (fun x hx => (hreg hx).2) hZ hz (by positivity)
  · simp only [symmetric_lattice hS]
    exact combined_size hν hQ hQ₄ hl hV hW hVs hVW

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Assemble
end
