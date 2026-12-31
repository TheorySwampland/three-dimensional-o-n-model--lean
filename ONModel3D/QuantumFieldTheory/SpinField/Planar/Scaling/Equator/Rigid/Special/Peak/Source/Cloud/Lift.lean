module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Taylor
import Mathlib.Tactic.Ring

/-! Account separately for each inserted label. The magnetic
weights of the mobile word cancel the source dimensions and
the volume factors, leaving only the fixed insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ R M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

variable {g : Point 2 → Point 2} {k f' : Point 2 → ℝ} {d : ℝ} {x : Config 2 n}
    {δ' R' M' : ℝ}

theorem join_map (g : Point 2 → Point 2) (z : Config 2 m) (x : Config 2 n) :
    g ∘ Fin.append z x = Fin.append (g ∘ z) (g ∘ x) := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Function.comp_apply, Fin.append_left]
  intro j
  simp only [Function.comp_apply, Fin.append_right]

theorem join_pos (hz : ∀ i, 0 < k (z i)) (hx : ∀ i, 0 < k (x i)) :
    ∀ i, 0 < k (Fin.append z x i) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact hz j
  intro j
  rw [Fin.append_right]
  exact hx j

theorem Chart.clear (h : Chart g k) (hz : ∀ i, 0 < k (z i)) (hx : ∀ i, 0 < k (x i)) :
    g ∘ x ∈ clear (g ∘ z) n ↔ x ∈ clear z n := by
  change Function.Injective (Fin.append (g ∘ z) (g ∘ x)) ↔ Function.Injective (Fin.append z x)
  rw [← join_map]
  exact ⟨fun hh _ _ he => hh (congrArg g he), fun hh i j he =>
    hh (h.injective (join_pos hz hx i) (join_pos hz hx j) he)⟩

theorem external_scales (hc : Paired A d g k) (hv : rank v ≤ 2) (hz : ∀ i, 0 < k (z i))
    (hx : ∀ i, 0 < k (x i)) (hh : x ∈ clear z n) :
    external A v z x = scales d k v z *
      (∏ i, k (x i) ^ (3-d)) * external A v (g ∘ z) (g ∘ x) := by
  unfold external
  have hr : rank (Fin.append v (fun _ : Fin n => some (0:Fin 2))) ≤ 2 := by
    simpa [rank, Finset.card_filter, Fin.sum_univ_add, -Finset.sum_boole] using hv
  rw [hc _ hr hh (join_pos hz hx), join_map]
  simp only [scales, Fin.prod_univ_add, Fin.append_left, Fin.append_right, dimension]

theorem factors (hf : ∀ y, 0 < k y → f' (g y) = k y ^ (-d) * f y)
    (hx : ∀ i, 0 < k (x i)) :
    (∏ i, k (x i) ^ (3-d)) * ∏ i, f (x i) =
      (∏ i, k (x i)^3) * ∏ i, f' ((g ∘ x) i) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, hf _ (hx i), ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add (hx i)]
  norm_num [sub_eq_add_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
