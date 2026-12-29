module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Orientation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

/-! Return of a signed motion after a choice of the outward normal, along
a sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (Normal shift IsReflectionPositiveState)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {β : ℝ}

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {i k : Fin 3} {a : Site}

theorem return_signed (hν : ∀ j, Row (θ j) (μ j))
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (q : Arm) (hik : q.1 ≠ k)
    (X Y : ℕ → Observable) (hX : ∀ j, IsBoundedObservable (X j))
    (hY : ∀ j, IsBoundedObservable (Y j))
    (hfinite : ∀ j, ∃ A B : Finset Site,
      DependsOn (X j) (A : Set Site) ∧ DependsOn (Y j) (B : Set Site))
    {d : ℕ → ℕ} {u : ℕ → ℤ}
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    (hx : ∀ᶠ j in atTop, DependsOn (X j) {x | coord q x ≤ u j - 2 * d j})
    (hy : ∀ᶠ j in atTop, DependsOn (Y j) {x | u j + 2 * d j ≤ coord q x})
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      pair (μ j) q.1 (sign q (u j - d j)) (X j) (X j) ≤ C ∧
      pair (μ j) q.1 (sign q (u j + d j)) (Y j) (Y j) ≤ C)
    (he : ∀ t : ℕ → ℕ, (∀ᶠ j in atTop, 10 * n j ≤ t j ∧ t j ≤ 11 * n j) →
      Tendsto (fun j => raw (μ j) (X j) (shift (Pi.single k (t j : ℤ)) (Y j))) atTop (𝓝 0)) :
    Tendsto (fun j => raw (μ j) (X j) (Y j)) atTop (𝓝 0) := by
  have hr (j : ℕ) := (hν j).reflected
  have h' : Tendsto (fun j => raw (μ j) (orient q (X j)) (orient q (Y j))) atTop (𝓝 0) := by
    refine propagation hν n hn (fun j => orient q (X j)) (fun j => orient q (Y j))
      (fun j => oriented_bounded q (hX j)) (fun j => oriented_bounded q (hY j))
      ?_ hik (fun j => 2 * d j) u ?_ ?_ ?_ ?_ ?_
    · intro j
      obtain ⟨A,B,hA,hB⟩ := hfinite j
      obtain ⟨S,hS⟩ := finite_pull hA q
      obtain ⟨T,hT⟩ := finite_pull hB q
      exact ⟨S,T,hS,hT⟩
    · obtain ⟨c,hc,hw⟩ := hd
      refine ⟨c,hc,hw.mono fun j hj => hj.trans ?_⟩
      exact_mod_cast (show d j ≤ 2 * d j by omega)
    · filter_upwards [hx] with j hj
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        oriented_depends q (fun t => t ≤ u j - 2*d j) hj
    · filter_upwards [hy] with j hj
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using
        oriented_depends q (fun t => u j + 2*d j ≤ t) hj
    · obtain ⟨C,hC,hb⟩ := hb
      refine ⟨C,hC,?_⟩
      filter_upwards [hb] with j hj
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),← pair_original,← pair_original,
        oriented_square (hr j) q (hX j),oriented_square (hr j) q (hY j)]
      exact hj
    · intro t ht
      refine (he t ht).congr fun j => ?_
      change _ = raw (μ j) (orient q (X j)) (shift (Pi.single k (t j : ℤ)) (orient q (Y j)))
      rw [oriented_shift q (tangential hik (t j)),oriented_raw (hr j) q (hX j) (bounded_shift
          (hY j) _)]
  exact h'.congr fun j => oriented_raw (hr j) q (hX j) (hY j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
