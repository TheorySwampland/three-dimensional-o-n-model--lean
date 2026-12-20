module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Moment
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Positivity

/-! Smooth approximation of the dyadic cell indicators in
longitudinal-zero/proof.md, line 33. The closed inner cell may be empty
or a singleton. The support is the open cell in either case. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open QFTInfra.Foundation
open Critical (RealTest)

theorem exists_cell_cutoff (j l : ℕ) (b : Cell j) :
    ∃ f : RealTest, HasCompactSupport (⇑f) ∧ (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Point 2, (∀ d, (2 : ℝ)^j * x d - (site j b d : ℝ) ∈
        Set.Icc (1/(2 : ℝ)^l) (1-1/(2 : ℝ)^l)) → f x = 1) ∧
      ∀ x : Point 2, f x ≠ 0 → ∀ d, (2 : ℝ)^j * x d - (site j b d : ℝ) ∈ Set.Ioo 0 1 := by
  let A (d : Fin 3) (x : Point 2) := (2 : ℝ)^j * x d - (site j b d : ℝ)
  let δ := 1/(2 : ℝ)^l
  let U := ⋂ d, A d ⁻¹' Set.Ioo 0 1
  let K := ⋂ d, A d ⁻¹' Set.Icc δ (1-δ)
  have hA (d) : Continuous (A d) :=
    (continuous_const.mul (continuous_apply d)).sub continuous_const
  have hu : IsOpen U := isOpen_iInter_of_finite fun d => isOpen_Ioo.preimage (hA d)
  have hk : IsClosed K := isClosed_iInter fun d => isClosed_Icc.preimage (hA d)
  have hδ : 0 < δ := by unfold δ; positivity
  have hku : K ⊆ U := by
    intro x hx
    refine Set.mem_iInter.mpr fun d => ?_
    have hd : A d x ∈ Set.Icc δ (1-δ) := Set.mem_iInter.mp hx d
    exact ⟨hδ.trans_le hd.1, hd.2.trans_lt (sub_lt_self _ hδ)⟩
  obtain ⟨f,hd,hr,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu hk hku
  let V (d : Fin 3) := Set.Icc ((site j b d : ℝ) / (2 : ℝ)^j)
    ((1 + (site j b d : ℝ)) / (2 : ℝ)^j)
  have hv : IsCompact {x : Point 2 | ∀ d, x d ∈ V d} :=
    isCompact_pi_infinite (s := V) fun _ => isCompact_Icc
  have hc : HasCompactSupport f := by
    refine hv.of_isClosed_subset (isClosed_tsupport f) (closure_minimal ?_ hv.isClosed)
    rw [hs]
    intro x hx d
    have hxd : A d x ∈ Set.Ioo 0 1 := Set.mem_iInter.mp hx d
    have hp : (0 : ℝ) < 2^j := by positivity
    exact ⟨(div_le_iff₀' hp).mpr (sub_pos.mp hxd.1).le,
      (le_div_iff₀' hp).mpr (sub_lt_iff_lt_add.mp hxd.2).le⟩
  refine ⟨hc.toSchwartzMap hd, hc, fun x => hr (Set.mem_range_self x),
    fun x hx => (he x).mp (Set.mem_iInter.mpr hx), ?_⟩
  intro x hx
  exact Set.mem_iInter.mp (show x ∈ U from hs ▸ (show x ∈ Function.support f from hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
