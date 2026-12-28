module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Contact.Orbit

/-! Averaging the marked spin over four points of its shell selects the
spin-two modes of the radial flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Insertion.Contact

open QFTInfra.CFT Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B q t : ℝ} {z : Point 2}

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {n : ℕ} {x : Point 2} {y : Config 2 n} {r ρ : ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

def AngularDecay (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ (t : ℝ), UnitRadius t → ∀ (k : Fin 3) (v : Space G Δ), rotate G Δ k v = -v →
    ‖flow G Δ t v‖ ≤ t ^ (4/5:ℝ) * ‖v‖

def marked (G : ScalarStressKernel 2 (Fin 2)) (Δ B h ρ : ℝ) (A : Tensor)
    (x : Point 2) (i : Fin 2) (l : Fin n → Fin 2) (y : Config 2 n) (z : Point 2) : ℝ :=
  splitStress G Δ B h A x (.inl ∘ Fin.cons i l) (Fin.cons (ρ • z + x) y)

theorem marked_sum (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : 0 < r) (hρ : 0 < ρ) (ht : UnitRadius (r*ρ)) (hz : Shell z)
    (hq : 0 < q) (hq' : q < 1/16) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x))
    (a : Mode) (i : Fin 2) :
    orbitSum a.1 (marked G Δ B (ρ*q) ρ (mode a) x i l y) z =
      ρ ^ (-(Δ+3)) * ⟪flow G Δ (r*ρ) (orbitSum a.1 (packet G Δ B q (mode a) i) z),
        receiver G Δ l hr hy hd⟫_ℝ := by
  have h₁ := hz.quarter a.1
  have h₂ := h₁.quarter a.1
  have h₃ := h₂.quarter a.1
  simp only [orbitSum, marked, map_add, inner_add_left, mul_add]
  rw [split_packet hc hb hr hρ ht hz hq hq' l hy hd,
    split_packet hc hb hr hρ ht h₁ hq hq' l hy hd,
    split_packet hc hb hr hρ ht h₂ hq hq' l hy hd,
    split_packet hc hb hr hρ ht h₃ hq hq' l hy hd]

theorem marked_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K₀ m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : AngularDecay G Δ) (hr : 0 < r) (hρ : 0 < ρ) (ht : UnitRadius (r*ρ))
    (hz : Shell z) (hq : 0 < q) (hq' : q < 1/16) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ j, 2 ≤ r * radius (y j - x))
    (a : Mode) (i : Fin 2) {C : ℝ} (hC : 0 < C)
    (hp : ∀ z, Shell z → ‖packet G Δ B q (mode a) i z‖ ≤ C) :
    |orbitSum a.1 (marked G Δ B (ρ*q) ρ (mode a) x i l y) z| ≤
      ρ ^ (-(Δ+3)) * ((r*ρ) ^ (4/5:ℝ) * (4*C) * (Wick.count n * orderedWeight Δ x y)) := by
  rw [marked_sum hc hb hr hρ ht hz hq hq' l hy hd, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hρ _)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_)
    (Real.rpow_pos_of_pos hρ _).le
  have hv := ha (r*ρ) ht a.1 _ (rotate_orbitSum hc hz hq hq' a i (B := B))
  exact mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left (norm_orbitSum hp _ hz)
    (Real.rpow_pos_of_pos ht.1 _).le)) (receiver_bound hν hS h hG hc l hr hy hd)
    (norm_nonneg _) (by positivity)

end Insertion.Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
