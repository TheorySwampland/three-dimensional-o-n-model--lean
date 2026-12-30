module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Turn.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Result
import Mathlib.Tactic.Linarith

/-! The tensor of the thermal nets is covariant under every orthogonal map of
the outer points and of the insertion. It is jointly continuous and obeys
the tensor laws of the rule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter MeasureTheory Matrix
open QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh
open Read (Apart)
open scoped Topology

variable (d : Design) {S : LatticeFamily} {K : Set (FieldLaw 2)} {Q : FieldLaw 2}
    {U H q γ η c C : ℝ} {n : ℕ}

section Changes

variable (h : d.Changes S K U q γ) (hU : 0 ≤ U) (hq : 0 ≤ q) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K)
include h hU hq hγ hS hg hη hc hC hK hKi

/-- The values of the levels converge at separate points. -/
theorem level_tendsto (hQ : Q ∈ K) (l : Fin n → Fin 2) {y : Config 2 n} (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) (i t : Fin 3) :
    Tendsto (fun j => d.levelValue S Q j l (relative y x) i t) atTop
      (𝓝 (d.limitTensor S Q n l y i t x)) := by
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  have hz : ∀ i, relative y x i ≠ 0 := fun i he => hx ⟨i,sub_eq_zero.mp he⟩
  have hz' : Function.Injective (relative y x) := fun i j he => hy (sub_left_injective he)
  obtain ⟨ρ,hap,hρ,hρ'⟩ := ((exists_apart hz hz').and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos))).exists
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [d.level_tail h hU hq hγ hS hg hη hc hC hK hKi hρ hρ'.le n (half_pos hε),
    d.size_eventually (r := 1) hρ] with j h₁ h₂
  have he := d.levelValue_spec (d.level_exists hS hg hη hc hC one_pos hρ hρ'.le h₂ Q l hap i t)
  rw [Real.dist_eq]
  exact (h₁ Q hQ n le_rfl l _ hap i t _ he).trans_lt (half_lt_self hε)

/-- The limiting tensor is covariant under all orthogonal matrices. -/
theorem limitTensor_orthogonal (hQ : Q ∈ K) (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) (O : Stress.Tensor) (hO : O.transpose * O = 1)
    (i t : Fin 3) : d.limitTensor S Q n l (O.mulVec ∘ y) i t (O.mulVec x) =
      ∑ a, ∑ b, O i a * O t b * d.limitTensor S Q n l y a b x := by
  have hm : Function.Injective O.mulVec := (Read.Turn.move O hO).injective
  have hi' : Function.Injective (Fin.cons (O.mulVec x) (O.mulVec ∘ y) : Fin (n+1) → Point 2) := by
    obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
    refine Fin.cons_injective_iff.mpr ⟨?_,hm.comp hy⟩
    rintro ⟨i,he⟩
    exact hx ⟨i,hm he⟩
  have hr : relative (O.mulVec ∘ y) (O.mulVec x) = fun i => O *ᵥ relative y x i :=
    funext fun i => (mulVec_sub O (y i) x).symm
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  have hz : ∀ i, relative y x i ≠ 0 := fun i he => hx ⟨i,sub_eq_zero.mp he⟩
  have hz' : Function.Injective (relative y x) := fun i j he => hy (sub_left_injective he)
  have hw : ∀ i, O *ᵥ relative y x i ≠ 0 := fun i he => hz i (hm (he.trans (mulVec_zero O).symm))
  obtain ⟨ρ,⟨hap,hap'⟩,hρ,hρ'⟩ := (((exists_apart hz hz').and
    (exists_apart hw (hm.comp hz'))).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos))).exists
  have h₁ := d.level_tendsto h hU hq hγ hS hg hη hc hC hK hKi hQ l (O.mulVec x) hi' i t
  have h₂ := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 3)) fun b _ =>
      (d.level_tendsto h hU hq hγ hS hg hη hc hC hK hKi hQ l x hi a b).const_mul (O i a * O t b)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [d.size_eventually (r := 1) hρ] with j hj
  rw [hr]
  exact d.levelValue_turn (d.scene hS hg hη hc hC (hK hQ) one_pos hρ hρ'.le hj) hO l hap hap' i t

end Changes

/-- The rule of the thermal nets together with its orthogonal covariance and
the resulting continuity and exchange laws. -/
theorem construct_covariant (hu : d.Settled S K H q γ) (hH : 0 ≤ H) (hγ : 0 < γ)
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hK : K ⊆ family S) (hKi : ∀ Q ∈ K, ∀ t : ℝ, action t Q ∈ K) :
    ∃ (D : ℝ) (f : Rule S K D), f.tensor = (fun Q _ => d.limitTensor S Q) ∧
      f.Common ∧ f.Visible ∧
      (∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
        Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
          f.tensor Q hQ n l (B.mulVec ∘ y) i j (B.mulVec x) =
            ∑ a, ∑ b, B i a * B j b * f.tensor Q hQ n l y a b x) ∧
      ∀ Q hQ, Curl.TensorLaw (f.tensor Q hQ) ∧ Motion.Regular (f.tensor Q hQ) ∧
        ∀ r > (0:ℝ), PairSwap (f.tensor Q hQ) r := by
  obtain ⟨U,q₁,γ₁,hU,hq₁,hγ₁,h₁⟩ := d.changes_of_settled hu hH hγ
  obtain ⟨D,f,hf,hc',hv⟩ := d.construct_of_settled hu hH hγ hS hg hη hc hC hK hKi
  have ht : ∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
        f.tensor Q hQ n l (B.mulVec ∘ y) i j (B.mulVec x) =
          ∑ a, ∑ b, B i a * B j b * f.tensor Q hQ n l y a b x := by
    rw [hf]
    intro Q hQ n l y x hi B hB i j
    exact d.limitTensor_orthogonal h₁ hU hq₁ hγ₁ hS hg hη hc hC hK hKi hQ l y x hi B hB i j
  exact ⟨D,f,hf,hc',hv,ht,fun Q hQ => f.laws hQ (hK hQ) fun l y x hi B hB => ht Q hQ l y x hi B hB⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
end
