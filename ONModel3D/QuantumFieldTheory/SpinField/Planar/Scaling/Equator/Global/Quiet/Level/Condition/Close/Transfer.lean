module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Span
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Tactic.Linarith

/-! A uniform comparison on finite patches passes to the physical
algebra. Use a simultaneous realization of each unitary on two vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Filter Equator.Loop.Time.Light
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Strong (Local unitaryFamily)
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x y : H} {M : VonNeumannAlgebra H} {ε : ℝ}

theorem unitary_test (h : ∀ u : unitary (H →L[ℂ] H), u.val ∈ M →
    ‖expect x u.val - expect y u.val‖ ≤ ε) : Read.Align.Close M x y (2*ε) := by
  have hclosed : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← M.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let B := StarSubalgebra.cstarAlgebra M.toStarSubalgebra (h_closed := hclosed)
  intro a ha hn
  let b : M.toStarSubalgebra := ⟨a,ha⟩
  obtain ⟨u,c,he,hc⟩ := @CStarAlgebra.exists_sum_four_unitary (↥M.toStarSubalgebra) B b
  let v (i : Fin 4) : unitary (H →L[ℂ] H) := ⟨(u i).val.val,
    Unitary.map_mem M.toStarSubalgebra.subtype (u i).property⟩
  have hh : a = ∑ i, c i • (v i).val := by
    have h' := congrArg M.toStarSubalgebra.subtype he
    rw [map_sum] at h'
    simp only [map_smul] at h'
    exact h'
  rw [hh,map_sum,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h₁ (i : Fin 4) : ‖expect x (c i • (v i).val) - expect y (c i • (v i).val)‖ ≤ ε/2 := by
    rw [map_smul,map_smul,← smul_sub,norm_smul]
    have hi : ‖c i‖ ≤ 1/2 := (hc i).trans (div_le_div_of_nonneg_right hn zero_le_two)
    exact (mul_le_mul hi (h (v i) (u i).val.property) (norm_nonneg _) (by norm_num)).trans_eq
      (by ring)
  exact (Finset.sum_le_sum fun i _ => h₁ i).trans_eq (by simp; ring)

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {D : ∀ i, VonNeumannAlgebra (E i)}
    {X Y : Ultra.sections E}

theorem transfer {n : ι → ℕ} (hn : Tendsto n U atTop) (h : Local J M D)
    (hx : Ultra.vector U X = J x) (hy : Ultra.vector U Y = J y)
    (hh : ∀ᶠ i in U, Read.Align.Close (D i) (X.val i) (Y.val i) ε) :
    Read.Align.Close M x y (2*ε) := by
  apply unitary_test
  intro u hu
  obtain ⟨v,hv,he⟩ := h.unitary_table hn hu (fun b : Bool => if b then x else y)
  have he₁ : Ultra.operator U (unitaryFamily v) (J x) = J (u.val x) := he true
  have he₂ : Ultra.operator U (unitaryFamily v) (J y) = J (u.val y) := he false
  have ht := ((Ultra.matrix_element U (unitaryFamily v) X X).sub
    (Ultra.matrix_element U (unitaryFamily v) Y Y)).norm
  rw [hx,hy,he₁,he₂,LinearIsometry.inner_map_map,LinearIsometry.inner_map_map] at ht
  apply le_of_tendsto ht
  filter_upwards [hh] with i hi
  exact hi (v i).val (hv i) ((v i).val.opNorm_le_bound zero_le_one fun z =>
    (Unitary.norm_map (v i) z).trans_le (one_mul _).ge)

theorem limit {v w : ℕ → H} (hv : Tendsto v atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 y))
    (h : ∀ᶠ i in atTop, Read.Align.Close M (v i) (w i) ε) :
    Read.Align.Close M x y ε := by
  intro a ha hn
  have ht := ((hv.inner (𝕜 := ℂ) ((a.continuous.tendsto x).comp hv)).sub
    (hw.inner (𝕜 := ℂ) ((a.continuous.tendsto y).comp hw))).norm
  exact le_of_tendsto ht (h.mono fun _ hi => hi a ha hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
