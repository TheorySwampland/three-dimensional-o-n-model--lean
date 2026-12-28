module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Expansion

/-! Obtain the initial polynomial estimate at every fixed complexity
from the two unnormalized magnetic columns. No comparison is assumed
between the columns. Only the moving denominator costs a power of
the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open Reheat (profile)
open scoped Topology

/-- The local column and the joint column each have a real component
expansion. The reference separation of the external legs is bounded
above, so their physical distance is at most a constant times `s`. -/
def Columns (P : FieldLaw 2) (Δ : ℝ) (F : ℝ → Set ℝ) : Prop :=
  ∃ (N : ℕ) (B D : ℝ), 0 < B ∧ 0 < D ∧ ∀ᶠ s in atTop, ∀ v ∈ F s,
    ∃ x y d : ℝ, Nonempty (Component.Expansion P Δ N B x) ∧
      Nonempty (Component.Expansion P Δ N B y) ∧ 0 < d ∧ d ≤ D ∧
      v = y / profile P (s * d) - x

variable {ν : State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {t : ℝ}
    {ℓ : ℕ → ℕ} {P Q : FieldLaw 2} {Δ C : ℝ} {F : ℝ → Set ℝ}

theorem Columns.coarse (hF : Columns P Δ F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop)
    (ht : 0 ≤ t) (hg : Relative (profile P)) (hC : 0 ≤ C) (hc : PairCost P Δ C) :
    Bound F 2 := by
  obtain ⟨N,B,D,hB,hD,hf⟩ := hF
  obtain ⟨c,hc',hlo⟩ := hg.denominator hD
  let A := B * Component.wickCost N C
  have hA : 0 < A := mul_pos hB (Component.wickCost_pos N C)
  refine ⟨A / c + A, add_pos (div_pos hA hc') hA, ?_⟩
  filter_upwards [hf, eventually_ge_atTop 1] with s he hs v hv
  obtain ⟨x,y,d,⟨e⟩,⟨f⟩,hd,hle,rfl⟩ := he v hv
  have hx : |x| ≤ A := e.bound hν hS hp h hT ht hC hc
  have hy : |y| ≤ A := f.bound hν hS hp h hT ht hC hc
  have hs' := zero_lt_one.trans_le hs
  have hpos := hg.positive _ (mul_pos hs' hd)
  have hy' : |y / profile P (s*d)| ≤ A / c * s ^ (2:ℝ) := by
    rw [abs_div, abs_of_pos hpos]
    refine (div_le_div₀ hA.le hy (by positivity) (hlo s d hs hd hle)).trans_eq ?_
    rw [Real.rpow_neg hs'.le]
    field_simp
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add hy'
    (hx.trans (le_mul_of_one_le_right hA.le (Real.one_le_rpow hs (by norm_num)))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
