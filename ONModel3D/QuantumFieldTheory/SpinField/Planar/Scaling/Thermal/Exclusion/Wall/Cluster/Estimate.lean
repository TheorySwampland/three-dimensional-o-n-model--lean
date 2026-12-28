module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Point

/-! The zeroth order is controlled by the critical first moment alone.
All positive orders can then use a single marked-source estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Cumulant (Low corrected)
open Thermal.Dose.Forest (Radius roots parents Ordered)
open Wall.Prediction (Pin Local front)

variable {B K n J k : ℕ} {T : ℕ → ℝ}
  {p : Pair} {X : Observable} {a C H U D E A η M : ℝ}

private theorem zero_order (x : Fin 0 → LatticeBond) (T : ℕ → ℝ) (n J : ℕ) (a C : ℝ)
    (hX : |∫ σ, X σ ∂vacuum| ≤ 1) :
    ∃ r : Fin 0 → ℝ, Radius n J x r ∧
      |∫ σ, corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum| ≤
        C ^ 0 * ∑ s ∈ roots (Fin 0) J, ∑ q ∈ parents s,
          Thermal.Dose.Forest.weight n a s q x r := by
  classical
  refine ⟨fun _ => 1, fun i => Fin.elim0 i, ?_⟩
  simp only [Finset.univ_eq_empty, empty_word, one_mul, pow_zero]
  have h₀ : (∅ : Finset (Fin 0)) ∈ roots (Fin 0) J := by simp [roots]
  let q : ↥((∅ : Finset (Fin 0))ᶜ) → Fin 0 := Subtype.val
  have hq : q ∈ parents (∅ : Finset (Fin 0)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i.val⟩
  refine hX.trans (le_trans ?_ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) h₀))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) hq)
  simp

theorem pointwise (h : Geometry p B K n) (hX : Local X (front B K n) M)
    (h0 : |∫ σ, X σ ∂vacuum| ≤ 1)
    (hJ : 0 < J) (ha : 0 ≤ a) (hC : 0 < C) (hp : Pin C)
    (hD : 1 ≤ D) (hc : C * H ≤ D) (hu : U ≤ D) (hE : 0 ≤ E)
    (hlow : Low (XY.freeState betaChi) T 1 n J a E)
    (hl : Thermal.Dose.Prediction.Local (XY.freeState betaChi) T 1 n J k a H)
    (hs : Thermal.Dose.Prediction.Single (XY.freeState betaChi) T 1 n J a U)
    (hk : 0 < k) (hA : 1 ≤ A) (hb : 64 * (k : ℝ) ≤ A)
    (hη : 0 < η) (ht : (A+2)^(2*J) * η < 1)
    (h₁ : η ≤ Ring.width B K) (h₂ : A * (A+2)^J * η ≤ Ring.width B K) :
    Pointwise B K T n J a (totalCost k η a C M D E) X := by
  rintro (_|m) x hx
  · exact zero_order x T n J a _ h0
  · simpa only [Fintype.card_fin] using
      positive_order h hx hX hJ ha hC hp hD hc hu hE hlow hl hs hk hA hb hη ht h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
