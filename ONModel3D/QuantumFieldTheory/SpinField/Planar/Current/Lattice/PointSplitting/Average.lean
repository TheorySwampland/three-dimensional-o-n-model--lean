module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Source

/-!
# The limit of the symmetric bonds

Both bonds of the average approach the origin in physical units. Against
separated spins each of them has the limit of the bond at the origin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open Stress.Fixed.Gap
open Stress.Fixed.Gap.Screen.Flow (atom atom_local)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → move
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing} {G : Mixed}
    {a : ℕ → Spacing} {m : ℕ} {l : Fin m → Fin 2} {x : ℕ → Fin m → Site} {y : Config 2 m}

theorem word_split (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (i : Fin 3) (l : Fin m → Fin 2) (p : Site) (x : Fin m → Site) :
    latticeCorrelation ν (Current.observable z) b (Fin.cons (vector i) (spin ∘ l))
      (Fin.cons p x) =
      b.val⁻¹ ^ 2 * ∫ σ, atom i (move p σ) * spinWord z b l x σ ∂ν.toMeasure := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  rw [← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun k _ => ?_)
  · refine (current_origin z b (axis i) p σ).trans ?_
    rw [show directed (axis i) = atom i from directed_axis i]
    rfl
  · simp [Current.observable, spin, spinValue, Pi.single_apply]

theorem bond_limit (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hG : ∀ u, ContinuousOn (G (m + 1) u) {y | Function.Injective y}) (ha : Vanishing a)
    (i : Fin 3) (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {p : ℕ → Site}
    (hp : Tendsto (fun k => position (a k) (p k)) atTop (𝓝 0)) :
    Tendsto (fun k => (a k).val⁻¹ ^ 2 *
      ∫ σ, atom i (move (p k) σ) * spinWord z (a k) l (x k) σ ∂ν.toMeasure) atTop
      (𝓝 (G (m + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y))) := by
  have hc : Tendsto (fun k => position (a k) ∘ (Fin.cons (p k) (x k) : Fin (m + 1) → Site)) atTop
      (𝓝 (withCenter y)) := by
    simp only [position_cons]
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hp
    · simpa using tendsto_pi_nhds.mp hx k
  exact (lattice_limit hs hG ha (Fin.cons (vector i) (spin ∘ l)) hy hc).congr
    fun k => word_split ν z (a k) i l (p k) (x k)

/-- The centered bonds contracted with a fixed vector. -/
theorem centered_limit (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hG : ∀ u, ContinuousOn (G (m + 1) u) {y | Function.Injective y}) (ha : Vanishing a)
    (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y))
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {ξ : ℕ → Site}
    (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 0)) (t : Point 2) :
    Tendsto (fun k => (a k).val⁻¹ ^ 2 *
      pairing ν (centered (ξ k) t) (spinWord z (a k) l (x k))) atTop
      (𝓝 (∑ i, t i * G (m + 1) (Fin.cons (vector i) (spin ∘ l)) (withCenter y))) := by
  have hzero : Tendsto (fun k => position (a k) (0 : Site)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k => (position_zero (a k)).symm
  have hend (i : Fin 3) :
      Tendsto (fun k => position (a k) (ξ k - Pi.single i 1)) atTop (𝓝 0) := by
    have hu : Tendsto (fun k => (a k).val • (Pi.single i 1 : Point 2)) atTop (𝓝 0) := by
      have h := (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha).smul_const
        (Pi.single i 1 : Point 2)
      rwa [zero_smul] at h
    have h := hξ.sub hu
    rw [sub_zero] at h
    refine h.congr fun k => ?_
    funext j
    by_cases hj : j = i
    · subst j
      simp [position, mul_sub]
    · simp [position, Pi.single_eq_of_ne hj]
  have hsum := tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((((bond_limit hs hG ha i l hy hx hzero).add
      (bond_limit hs hG ha i l hy hx (hend i))).const_mul (1 / 2)).const_mul (t i))
  have hv (i : Fin 3) (g : ℝ) : t i * (1 / 2 * (g + g)) = t i * g := by ring
  simp only [hv] at hsum
  refine hsum.congr fun k => ?_
  have hw := spinWord_bounded z (a k) l (x k)
  have h₁ (i : Fin 3) (p : Site) : Integrable
      (fun σ => atom i (move p σ) * spinWord z (a k) l (x k) σ) ν.toMeasure :=
    (((atom_local i).bounded.translate p).mul hw).integrable ν
  have he (σ : SpinConfiguration 2) : centered (ξ k) t σ * spinWord z (a k) l (x k) σ =
      ∑ i, t i * (1 / 2 * (atom i (move 0 σ) * spinWord z (a k) l (x k) σ +
        atom i (move (ξ k - Pi.single i 1) σ) * spinWord z (a k) l (x k) σ)) := by
    have hm (i : Fin 3) : middle (ξ k) i σ = 1 / 2 * (atom i (move 0 σ) +
        atom i (move (ξ k - Pi.single i 1) σ)) := by
      have h₀ : move 0 σ = σ := funext fun s => congrArg σ (zero_add s)
      rw [h₀]
      rfl
    simp only [centered, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [pairing, he]
  have hi (i : Fin 3) : Integrable (fun σ => t i * (1 / 2 *
      (atom i (move 0 σ) * spinWord z (a k) l (x k) σ +
        atom i (move (ξ k - Pi.single i 1) σ) * spinWord z (a k) l (x k) σ))) ν.toMeasure :=
    (((h₁ i 0).add (h₁ i (ξ k - Pi.single i 1))).const_mul (1 / 2)).const_mul (t i)
  rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, integral_add (h₁ i _) (h₁ i _)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
