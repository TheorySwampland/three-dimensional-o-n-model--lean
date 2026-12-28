module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Oriented
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! A balanced table may be enumerated as a list of opposite-charge
pairs. The zeroth term in this enumeration is the vacuum. The uniform
upper estimate applies also to the term with the new pair reversed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open NonGaussian.Bridge.Arm (readCharge_one)
open Reheat (kernel profile)
open scoped Topology

def neutral : (m : ℕ) → Fin (2*m) → Bool
  | 0 => Fin.elim0
  | m+1 => append true (neutral m)

variable {n : ℕ} {ν : State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {t : ℝ} {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {Δ C : ℝ}

theorem vacuum (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (y : Config 2 0) : cosine P (neutral 0) y = 1 := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  have he := grid (n := 0) hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated
    (neutral 0) (y := y) (Function.injective_of_subsingleton _)
  simp only [charge, Finset.univ_eq_empty, Finset.prod_empty, readCharge_one,
    pow_zero, mul_one] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

/-- All Cartesian coefficients of one signed word fit inside this
single allowance, independently of the positions and their signs. -/
def expansion (P : FieldLaw 2) (Δ : ℝ) (s : Fin n → Bool) (y : Config 2 n)
    (d : Fin n → ℝ) (hd : Component.Distances y d) :
    Component.Expansion P Δ n (2^n) ((∏ i, d i ^ Δ) * cosine P s y) :=
  ⟨n, le_rfl, y, d, hd, coefficient s, cost s, rfl⟩

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hc : PairCost P Δ C) (s : Fin n → Bool) (y : Config 2 n)
    {d : ℝ} (hd : d ∈ Set.Ioc 0 1) (hy : ∀ i j, i ≠ j → d ≤ dist (y i) (y j)) :
    d ^ (Δ * n) * cosine P s y ≤ 2^n * Component.wickCost n C := by
  have h₀ : Component.Distances y (fun _ => d) := ⟨fun _ => hd, hy⟩
  have he := (expansion P Δ s y _ h₀).bound hν hS hp h hT ht hC hc
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_mul_natCast hd.1.le] at he
  exact (le_abs_self _).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
