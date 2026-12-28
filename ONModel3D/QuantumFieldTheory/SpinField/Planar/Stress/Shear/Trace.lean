module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Color

/-! Internal spin symmetry of the fourth moment suffices to identify
the full matrix of three-point amplitudes up to one common number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ B : ℝ}

/-- The trace over the first two colors is a scalar matrix in the other
two. Only distinct points enter this condition. -/
def ScalarTrace (P : Four) : Prop :=
  ∀ i j : Fin 2, ∀ x : Config 2 4, Function.Injective x →
    (∑ r : Fin 2, P ![r, r, i, j] x) =
      if i = j then ∑ r : Fin 2, P ![r, r, 0, 0] x else 0

theorem spin_trace (hp : ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (i j : Fin 2) (x : Config 2 4) (hx : Function.Injective x) :
    (∑ r : Fin 2, G 4 ![.inl r, .inl r, .inl i, .inl j] x) =
      if i = j then ∑ r : Fin 2, G 4 ![.inl r, .inl r, .inl 0, .inl 0] x else 0 := by
  have he (a b r : Fin 2) :
      G 4 ![.inl r, .inl r, .inl a, .inl b] x = P ![r, r, a, b] x := by
    have hl : (Sum.inl (β := Tensor) ∘ ![r, r, a, b]) = ![.inl r, .inl r, .inl a, .inl b] := by
      funext k
      fin_cases k <;> rfl
    rw [← hl]
    exact hm _ _ hx
  simp only [he]
  exact hp i j x hx

theorem split_trace (hp : ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    {h : ℝ} (hh : 0 < h) (h1 : h < 1)
    (Δ B : ℝ) (A : Tensor) (i j : Fin 2) (t : Bool) :
    splitStress G Δ B h A 0 ![.inl i, .inl j] ![unitDiagonal t, -unitDiagonal t] =
      if i = j then splitStress G Δ B h A 0 ![.inl 0, .inl 0]
        ![unitDiagonal t, -unitDiagonal t] else 0 := by
  have he (k : Fin 3) (s : Bool) :=
    spin_trace hp hm i j _ (distinct (smul_ne_zero hh.ne' (faceDirection_ne_zero k s))
      (unit_ne_zero t) (by
        rw [radius_smul hh.le, faceDirection_unit, unit_radius, mul_one]
        exact h1.ne))
  simp only [splitStress, zero_add, zero_sub]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    exact (he k s).trans (ite_eq_left hij)
  · rw [ite_eq_right hij]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ =>
      Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_)
    exact (he k s).trans (ite_eq_right hij)

theorem triple_trace (hp : ScalarTrace P)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (A : Tensor) (ha : A.IsSymm) (i j : Fin 2) (t : Bool) :
    G 3 ![.inr A, .inl i, .inl j] ![0, unitDiagonal t, -unitDiagonal t] =
      if i = j then G 3 ![.inr A, .inl 0, .inl 0] ![0, unitDiagonal t, -unitDiagonal t]
      else 0 := by
  have hu := unit_ne_zero t
  have ht (p q : Fin 2) := hs 2 ![.inl p, .inl q] ![unitDiagonal t, -unitDiagonal t] 0
    (injective_three hu.symm (neg_ne_zero.mpr hu).symm (unit_opposite t)) A ha
  refine tendsto_nhds_unique (ht i j) ?_
  have he : (fun h => splitStress G Δ B h A 0 ![.inl i, .inl j]
      ![unitDiagonal t, -unitDiagonal t]) =ᶠ[𝓝[>] 0] fun h =>
      if i = j then splitStress G Δ B h A 0 ![.inl 0, .inl 0]
        ![unitDiagonal t, -unitDiagonal t] else 0 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hh hh'
    exact split_trace hp hm hh hh' Δ B A i j t
  apply Tendsto.congr' he.symm
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact ht 0 0
  · simp only [ite_eq_right hij]
    exact tendsto_const_nhds

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
