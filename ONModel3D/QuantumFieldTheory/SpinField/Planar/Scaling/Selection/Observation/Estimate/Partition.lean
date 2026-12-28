module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Boundary

/-! Reconstruct a truncated velocity test from its relative lattice
shells. The partition condition is a finite identity at each single
site, independent of the state, the tensor and the magnetic labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical MeasureTheory NonGaussian Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

/-- Choose a divergence component or a tensor entry. -/
abbrev Channel := Fin 3 ⊕ (Fin 3 × Fin 3)

def observable (a : Spacing) (U : Raw) : Channel → Observable
  | .inl j => vector a U j
  | .inr (i, j) => tensor a U i j

structure Partition (a : Spacing) extends Family a where
  channel : ℕ → Channel
  anchor : ℕ → Site → Site

structure Window (n : ℕ) where
  χ : (Fin n → Site) → Site → ℝ
  finite : ∀ x, (Function.support (χ x)).Finite
  v : (Fin n → Site) → Fin 3 → Site → ℝ
  mask : Insertion.Mask n

namespace Partition

variable {a : Spacing} {n : ℕ} (P : Partition a) (W : Window n) (x : Fin n → Site)

def insertion (U : Raw) : Insertion a :=
  ⟨P.toFamily, P.anchor, fun k z => move z (observable a U (P.channel k))⟩

def coefficient (j : Fin n) (k : ℕ) (y : Site) : ℝ :=
  let z := y - P.anchor k (x j)
  if z ∈ (P.shell k).offsets then (P.shell k).w z * W.mask x j k z else 0

def Covers : Prop :=
  ∀ y : Site, ∀ Y : Channel → ℝ,
    (∑ j, ∑ k ∈ P.levels, P.coefficient W x j k y * Y (P.channel k)) =
      (∑ j, W.χ x y * radial a (W.v x) j y * Y (.inl j)) +
        ∑ j, ∑ i, edge a (W.χ x) (W.v x) i j y * Y (.inr (i, j))

private theorem shifted (j : Fin n) (k : ℕ) (Y : Site → ℝ) :
    HasSum (fun y => P.coefficient W x j k y * Y y)
      (∑ z ∈ (P.shell k).offsets,
        (P.shell k).w z * (W.mask x j k z * Y (P.anchor k (x j) + z))) := by
  refine (Equiv.addLeft (P.anchor k (x j))).hasSum_iff.mp ?_
  let f (z : Site) := P.coefficient W x j k (P.anchor k (x j) + z) * Y (P.anchor k (x j) + z)
  have hz (z) (h : z ∉ (P.shell k).offsets) : f z = 0 := by
    simp [f, coefficient, h]
  have he : (∑ z ∈ (P.shell k).offsets, f z) =
      ∑ z ∈ (P.shell k).offsets, (P.shell k).w z * (W.mask x j k z * Y (P.anchor k (x j) + z)) :=
    Finset.sum_congr rfl fun z hz => by simp [f, coefficient, hz, mul_assoc]
  rw [← he]
  exact hasSum_sum_of_ne_finset_zero hz

theorem expand (hc : P.Covers W x) (Y : Channel → Site → ℝ) :
    P.total (fun j k z => W.mask x j k z * Y (P.channel k) (P.anchor k (x j) + z)) =
      a.val ^ 3 * ((∑' y, ∑ j, W.χ x y * radial a (W.v x) j y * Y (.inl j) y) +
        ∑' y, ∑ j, ∑ i, edge a (W.χ x) (W.v x) i j y * Y (.inr (i, j)) y) := by
  classical
  let A (y) := ∑ j, W.χ x y * radial a (W.v x) j y * Y (.inl j) y
  let B (y) := ∑ j, ∑ i, edge a (W.χ x) (W.v x) i j y * Y (.inr (i, j)) y
  let R := ∑ j, ∑ k ∈ P.levels, ∑ z ∈ (P.shell k).offsets,
    (P.shell k).w z * (W.mask x j k z * Y (P.channel k) (P.anchor k (x j) + z))
  have h := hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sum (s := P.levels) fun k _ => P.shifted W x j k (Y (P.channel k))
  have hAB : HasSum (fun y => A y + B y) R :=
    h.congr_fun fun y => (hc y (fun c => Y c y)).symm
  have hA : Summable A := by
    refine summable_of_ne_finset_zero (s := (W.finite x).toFinset) fun y hy => ?_
    have hz : W.χ x y = 0 := not_not.mp (mt (W.finite x).mem_toFinset.mpr hy)
    simp [A, hz]
  have hB : HasSum B (R - ∑' y, A y) :=
    (hAB.sub hA.hasSum).congr_fun fun y => (add_sub_cancel_left (A y) (B y)).symm
  change _ = a.val ^ 3 * ((∑' y, A y) + ∑' y, B y)
  rw [hB.tsum_eq, add_sub_cancel]
  simp only [Family.total, Family.leg, Shell.integrate, R, Finset.mul_sum]

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
