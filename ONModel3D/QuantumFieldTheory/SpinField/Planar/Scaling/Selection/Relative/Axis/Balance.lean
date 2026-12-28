module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Law

/-! Pull the unit-axis test back to the actual finite reports.
The same kernels are evaluated in every coefficient algebra of
the given order. The ordinary pairing is read against the original
letter law, before imposing any higher-order equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Module MvPowerSeries Filter
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (origin residue read)
open scoped Topology

variable {A ι : Type} [Fintype A] {c n M : ℕ}
    {p : Pattern A → MvPowerSeries ι ℝ} {F : ι → MvPowerSeries ι ℝ}
    {K : Channel c A} {hz : ∀ i, constantCoeff (F i) = 0}

namespace Axis

variable (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

def table (p : Pattern A → MvPowerSeries ι ℝ)
    (H : Kernel A (QuotientRing ι F M)) (i j : ι) : Jet ℂ n :=
  (ψ (H.gram p i j)).val

theorem symmetric (H : Kernel A (QuotientRing ι F M)) (i j : ι) :
    table ψ p H i j = table ψ p H j i := by
  rw [table,table,Kernel.gram,Kernel.gram,H.pair_swap]

variable [Fintype ι]

theorem defect (H : Kernel A (QuotientRing ι F M))
    (hc : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    [DecidableEq ι] (i j : ι) :
    (ψ (H.defect K p i j)).val =
      pair (table ψ p H) (unit i) (advance ψ (unit j)) -
      pair (table ψ p H) (advance ψ (unit i)) (unit j) := by
  rw [advance_unit,advance_unit,map_add,map_add,LinearMap.add_apply,add_sub_add_left_eq_sub,
    pair_left,pair_right,← H.defect_eq hc hz]
  let φ := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  have hφ (x) : (ψ x).val = φ x := rfl
  simp only [table,derivative,hφ]
  simp only [map_sub,map_sum,map_mul]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [Kernel.gram,Kernel.gram,H.pair_swap]

end Axis

variable [Fintype ι] [MeasurableSpace A] {q : Letters A} {B : ι → ι → ℝ}

def Axial (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, constantCoeff (F i) = 0) (B : ι → ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ H : ℕ → Kernel A (QuotientRing ι F M),
    (∀ i j, Tendsto (fun s => ((H s).changeRing (residue F M hz).toRingHom).pair (frequency q)
      (origin ι ∘ variation p i) (origin ι ∘ variation p j)) atTop (𝓝 (B i j))) ∧
    ∀ n ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n, ∃ τ : ℝ, τ ≠ 0 ∧
      Axis.Along τ (Axis.advance ψ) (Axis.table ψ p ∘ H)

theorem Axial.balanced (h : Axial q p F hz B) (hc : Carries K p F)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    Balanced K q p F hz B := by
  classical
  intro M
  obtain ⟨H,h₀,hH⟩ := h M
  refine ⟨H,h₀,?_⟩
  intro n hn ψ i j L
  obtain ⟨τ,ht,hτ⟩ := hH n hn ψ
  have he := (hτ.transfer ht (Axis.nilpotent ψ hd) (Axis.unit i) (Axis.unit j) L).neg
  rw [neg_zero] at he
  refine he.congr fun s => ?_
  rw [← map_neg,neg_sub,Axis.defect ψ (H s) hc hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
