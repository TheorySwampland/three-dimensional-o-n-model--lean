module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Line
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Projection

/-! Pass from strictly positive profiles to arbitrary nonnegative profiles on a stable interaction. The two directions may have different supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

open StatisticalMechanics.LeeYang
open MvPolynomial (affineLineRestriction)
variable {I : Type*} [Fintype I] {N : ℕ+} {i : Fin N} {x e v : Axis I N → ℝ}
    {P : ℕ → MvPolynomial (Axis I N) ℝ} {M : ℝ} {H : (I → Spin N) → ℝ}
    {f g : I → ℝ}

def along (x e : Axis I N → ℝ) (r : ℝ) (P : MvPolynomial (Axis I N) ℝ) : ℕ → ℝ :=
  (C r * affineLineRestriction x e P).coeff

omit [Fintype I] in
theorem continuous_along (x : Axis I N → ℝ) (r : ℝ) (P : MvPolynomial (Axis I N) ℝ) :
    Continuous fun e => along x e r P :=
  continuous_pi fun n => by
    simp only [along,coeff_C_mul,← eval_part]
    exact continuous_const.mul ((part P x n).continuous_eval)

theorem continuous_dir_along (x e : Axis I N → ℝ) (r : ℝ)
    (P : MvPolynomial (Axis I N) ℝ) :
    Continuous fun v => along x e r (dir v P) := by
  apply continuous_pi
  intro n
  simp only [along,coeff_C_mul,← eval_part,part_dir]
  simp only [dir,map_sum,map_mul,MvPolynomial.eval_C]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_apply j).mul continuous_const)

omit [Fintype I] in
theorem beam_limit (f : I → ℝ) (i : Fin N) :
    Tendsto (fun t : ℝ => beam (fun j => f j + t) i) (𝓝[>] 0) (𝓝 (beam f i)) := by
  apply tendsto_pi_nhds.mpr
  rintro (_ | ⟨j,k⟩)
  · exact tendsto_const_nhds
  by_cases hk : k = i
  · simp only [beam_some,ite_eq_left hk]
    simpa only [Pi.add_apply,id_eq,add_zero] using!
      ((continuous_const (y := f j)).add continuous_id).continuousWithinAt
        (x := (0:ℝ)) (s := Set.Ioi (0:ℝ)) |>.tendsto
  simp only [beam_some,ite_eq_right hk]
  exact tendsto_const_nhds

theorem beam_bound [Nonempty I] (hs : Stable i P) (hf : ∀ j, 0 ≤ f j)
    (hg : ∀ j, 0 ≤ g j) (hm : 0 < m) (hx : MvPolynomial.eval x (P m) ≠ 0) :
    Bounded (along x (beam f i) (MvPolynomial.eval x (P m))⁻¹ (P m))
      (along x (beam f i) (MvPolynomial.eval x (P m))⁻¹ (dir (beam g i) (P m))) := by
  obtain ⟨hd,he⟩ := hs m hm
  let r := (MvPolynomial.eval x (P m))⁻¹
  have hl : 0 < level I m := Nat.mul_pos Fintype.card_pos (by positivity)
  refine pass (l := 𝓝[>] (0:ℝ)) ((continuous_along x r (P m)).continuousAt.tendsto.comp (beam_limit f i))
    ((continuous_along x r (dir (beam g i) (P m))).continuousAt.tendsto.comp (beam_limit f i)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  let u := beam (fun j => f j + t) i
  have hu : u ∈ future I i := future_beam i fun j => add_pos_of_nonneg_of_pos (hf j) ht
  refine pass (l := 𝓝[>] (0:ℝ)) (tendsto_const_nhds (x := along x u r (P m)))
    ((continuous_dir_along x u r (P m)).continuousAt.tendsto.comp (beam_limit g i)) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hv := future_beam i (fun j => add_pos_of_nonneg_of_pos (hg j) hs)
  exact line_bound hl hd (he u hu)
    (fun _ _ ha hb => he _ (future_add (future_smul hv ha) (future_smul hu hb))) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
