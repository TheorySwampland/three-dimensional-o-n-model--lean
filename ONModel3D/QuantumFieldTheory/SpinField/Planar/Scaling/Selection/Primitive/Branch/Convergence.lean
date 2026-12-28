module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Euler
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Majorant
import Mathlib.Tactic.Positivity

/-! A factorial estimate for iterated directional derivatives at the
base point implies convergence after pullback to each convergent
parametrization. Only the initial observation values need bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open MvPowerSeries Selection.Terminal
open UniqueCFT.Rigidity.Approx (Bound Conv)

variable {ι α β : Type} {T : Observation ι α}

/-- Each observation has its own constant. All direction words of a
given length at that starting observation use the same bound. -/
def Growth (T : Observation ι α) : Prop :=
  ∀ z, ∃ C > (0:ℝ), ∀ w : List ι,
    ‖T.seed (w.foldl T.shift z)‖ ≤ C^(w.length+1) * w.length.factorial

private theorem radius {q : ι → MvPowerSeries β ℂ} (hq : ∀ i, Conv (q i)) (s : Finset ι) :
    ∃ r > (0:ℝ), ∀ i ∈ s, ∃ B, Bound (q i) Finsupp.degree r B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨r,hr,hh⟩ := ih
    obtain ⟨t,ht,B,hb⟩ := hq i
    have h := lt_min hr ht
    refine ⟨_,h,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨B,hb.mono h.le (min_le_right _ _)⟩
    obtain ⟨D,hd⟩ := hh j hj
    exact ⟨D,hd.mono h.le (min_le_left _ _)⟩

variable [Fintype ι] [Fintype β] {p : α → MvPowerSeries β ℂ} {q : ι → MvPowerSeries β ℂ}

private theorem estimate (hp : ∀ z, constantCoeff (p z) = T.seed z)
    (he : ∀ z, euler (p z) = ∑ i, p (T.shift z i) * q i)
    (hz : ∀ i, constantCoeff (q i) = 0)
    {r : ℝ} (hr : 0 < r) {B : ι → ℝ} (hb : ∀ i, Bound (q i) Finsupp.degree r (B i))
    {z : α} {C A : ℝ} (hc : 0 < C) (ha : 1 ≤ A) (hB : C * (∑ i, B i) ≤ A)
    (ht : ∀ w : List ι, ‖T.seed (w.foldl T.shift z)‖ ≤ C^(w.length+1) * w.length.factorial)
    (w : List ι) (d : β →₀ ℕ) (n : ℕ) (hd : d.degree = n) :
    ‖coeff d (p (w.foldl T.shift z))‖ * r^d.degree ≤ majorant C A w.length n := by
  induction n using Nat.strong_induction_on generalizing w d with
  | ind n ih =>
    cases n with
    | zero =>
      have hh := (Finsupp.degree_eq_zero_iff d).mp hd
      rw [hd,hh,coeff_zero_eq_constantCoeff_apply,hp,pow_zero,mul_one,
        majorant,rise_initial,pow_zero,mul_one]
      exact ht w
    | succ n =>
      have hn (u : α) : ‖coeff d (euler (p u))‖ = (n+1:ℝ) * ‖coeff d (p u)‖ := by
        rw [coeff_euler,norm_mul,Complex.norm_natCast,hd,Nat.cast_succ]
      apply le_of_mul_le_mul_left _ (show 0 < (n+1:ℝ) by positivity)
      refine le_trans ?_ (majorant_step hc.le ha hB w.length n)
      rw [← mul_assoc,← hn,he,map_sum]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr.le _)).trans ?_
      rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => coeff_product hr.le (hb i) (hz i)
        (majorant_nonneg hc.le ha _ _) ?_
      intro x hx
      have hl := hx.trans_eq hd
      have hu := ih x.degree hl (w ++ [i]) x rfl
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,
        List.length_singleton] at hu
      exact hu.trans (majorant_mono hc.le ha _ (Nat.le_of_lt_succ hl))

theorem Growth.converges (h : Growth T)
    (hp : ∀ z, constantCoeff (p z) = T.seed z)
    (he : ∀ z, euler (p z) = ∑ i, p (T.shift z i) * q i)
    (hz : ∀ i, constantCoeff (q i) = 0) (hq : ∀ i, Conv (q i)) (z : α) : Conv (p z) := by
  obtain ⟨r,hr,hr'⟩ := radius hq Finset.univ
  choose B hb using fun i => hr' i (Finset.mem_univ _)
  obtain ⟨C,hc,ht⟩ := h z
  let A := max 1 (C * (∑ i, B i))
  have ha : 1 ≤ A := le_max_left _ _
  apply conv_of_estimate hr hc.le (zero_lt_one.trans_le ha)
  intro d
  simpa only [List.foldl_nil,List.length_nil,majorant,rise,zero_add,pow_one,mul_one] using
    estimate hp he hz hr hb hc ha (le_max_right _ _) ht [] d d.degree rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
