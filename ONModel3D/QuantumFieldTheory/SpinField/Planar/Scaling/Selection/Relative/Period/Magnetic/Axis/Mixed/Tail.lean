module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Projection
public import UniqueCFT.Analysis.Rigidity.Ward.Generator
public import UniqueCFT.Analysis.Rigidity.Ward.RemoteLimit
public import UniqueCFT.Analysis.Rigidity.Ward.FlowPower

/-! Decay with the fifth power at the added point only requires a nilpotent rate
on the range of the added labels. All other transport times stay bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

open Selection.Return.Local.Response

open UniqueCFT.Rigidity.Ward (Kernel WardLaw Joint TailKernel flow Position)
open UniqueCFT.Rigidity.Profile (Config separation place extend)
open Finset Set
open scoped Matrix

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {D : E →L[ℝ] E}

theorem projected_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {D₀ : F →L[ℝ] F} (hD : IsNilpotent D₀) (j : F →L[ℝ] E) (p : E →L[ℝ] F)
    (hj : ∀ x, j (D₀ x) = D (j x)) {K : UniqueCFT.Rigidity.Ward.Kernel (Option ι) E V} (hk : WardLaw D K)
    (hs : ∀ y ∈ (separation (Option ι)).region, Joint K y) : TailKernel (restricted (j.comp p) K) := by
  intro v A hA hr
  let u := trim (j.comp p) v
  obtain ⟨M,δ,hM,hδ,hAM⟩ := compact_roomy hA hr
  obtain ⟨k,hD⟩ := hD
  obtain ⟨B,hB,h₁⟩ := UniqueCFT.Rigidity.Ward.flow_growth hD
  have hc : Continuous (flow D) := continuous_iff_continuousAt.mpr fun t =>
    (UniqueCFT.Rigidity.Ward.flow_deriv D t).continuousAt
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hc.continuousOn
  let C₁ := max (‖j‖*B*‖p (v none)‖) (C*‖u‖)
  have hC₁ : 0 ≤ C₁ := le_max_of_le_left (by positivity)
  obtain ⟨C₂,hC₂,h₂⟩ := log_power k
  let β := 1/(4*(1+M))
  have hβ : 0 < β := by positivity
  let M' := max (2*M) (1/β^2)
  let δ' := min (δ/4) (1/(32*β^2))
  have hδ' : 0 < δ' := lt_min (by positivity) (by positivity)
  let M₁ := C₁*2^k
  obtain ⟨C₀,hC₀,h₀⟩ := kernel_bound hs (roomy_compact (κ := Option ι) (M := M') δ')
    (roomy_region M' hδ') M₁
  let n := Fintype.card ι
  refine ⟨1,4*(1+M),Real.exp (3*n)*(C₂*C₀)*β^(-5:ℝ),one_pos,by positivity,fun y hy z hz => ?_⟩
  let c := push β z
  let N := 1+β^2*(z ⬝ᵥ z)
  have hz₀ : 0 < ‖z‖ := lt_trans (by positivity) hz
  have hz₂ : ‖z‖^2 ≤ z ⬝ᵥ z := square_lower z
  have hzβ : 1 ≤ β^2*(z ⬝ᵥ z) := by
    have h₃ : 1 ≤ β*‖z‖ := by
      have h₄ : β*(4*(1+M)) = 1 := by dsimp only [β]; field_simp
      rw [← h₄]
      exact mul_le_mul_of_nonneg_left hz.le hβ.le
    calc
      1 ≤ (β*‖z‖)^2 := one_le_pow₀ h₃
      _ = β^2*‖z‖^2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hz₂ (sq_nonneg β)
  have hN : 1 ≤ N := by dsimp only [N]; linarith
  have hyM (i : ι) : place y i ⬝ᵥ place y i ≤ M := (hAM hy).1 i
  let x := extend y z
  have hx₀ : place x none = z := rfl
  have hx₁ (i : ι) : place x (some i) = place y i := rfl
  have hfar (i : ι) : (z ⬝ᵥ z)/4 ≤ (z-place y i) ⬝ᵥ (z-place y i) := by
    have h₃ := square_far z (place y i)
    have h₄ : 16*(1+M)^2 ≤ z ⬝ᵥ z := by
      refine le_trans ?_ hz₂
      calc
        16*(1+M)^2 = (4*(1+M))^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hz.le 2
    have h₅ := hyM i
    nlinarith
  have hzz : 0 < z ⬝ᵥ z := lt_of_lt_of_le (by positivity) hz₂
  have hxi : Function.Injective (place x) := by
    have hyi := (UniqueCFT.Rigidity.Profile.separation_extend_iff (x := y) (z := z) (r := 0))
    rintro (_|i) (_|j) hij
    · rfl
    · have h₃ := hfar j
      rw [show z = place y j from hij,sub_self,zero_dotProduct] at h₃
      rw [show z = place y j from hij] at hzz
      linarith
    · have h₃ := hfar i
      rw [show z = place y i from hij.symm,sub_self,zero_dotProduct] at h₃
      rw [show z = place y i from hij.symm] at hzz
      linarith
    · by_contra hn
      have h₃ := (hAM hy).2 i j fun h => hn (congrArg some h)
      rw [show place y i = place y j from hij,sub_self,zero_dotProduct] at h₃
      exact hδ.not_ge h₃
  have hf₀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := push_far hβ z ht
  have hf₁ (i : ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) := push_near hM rfl z (place y i) (hyM i) ht
  have hone : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  obtain ⟨_,htrans⟩ := bend_transport hk hs c hxi (fun p t ht => by
    cases p with
    | none => exact lt_of_lt_of_le one_pos (hf₀ ht).1
    | some i => exact lt_of_lt_of_le (by norm_num) (hf₁ i ht).1) u
  let X : UniqueCFT.Rigidity.Profile.Config (Option ι) := fun j => bend c (place x j.1) 1 j.2
  let l (p : Option ι) := Real.log (factor c (place x p) 1)
  have hl₁ (i : ι) : |l (some i)| ≤ 1 := by
    have h₃ := hf₁ i hone
    have h₄ : 0 < factor c (place y i) 1 := lt_of_lt_of_le (by norm_num) h₃.1
    refine abs_le.mpr ⟨?_,?_⟩
    · have h₅ := Real.log_le_log (by norm_num) h₃.1
      have h₆ : Real.log (1/2) = -Real.log 2 := by rw [one_div,Real.log_inv]
      have h₇ := Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2:ℝ) ≠ 1)
      change -1 ≤ Real.log (factor c (place y i) 1)
      linarith
    · have h₅ := Real.log_le_log h₄ h₃.2
      have h₇ := Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2:ℝ) ≠ 1)
      change Real.log (factor c (place y i) 1) ≤ 1
      linarith
  have hσ := hf₀ hone
  have hσ₀ : 0 < factor c z 1 := lt_of_lt_of_le one_pos hσ.1
  have hl₀ : 0 ≤ l none := Real.log_nonneg hσ.1
  have hX : X ∈ roomy (Option ι) M' δ' := by
    constructor
    · rintro (_|i)
      · change bend c z 1 ⬝ᵥ bend c z 1 ≤ M'
        rw [bend_square c z hσ₀.ne']
        refine le_trans ?_ (le_max_right _ _)
        rw [div_le_div_iff₀ hσ₀ (by positivity)]
        have h₃ := hσ.2.1
        nlinarith
      · change bend c (place y i) 1 ⬝ᵥ bend c (place y i) 1 ≤ M'
        have h₃ := hf₁ i hone
        have h₄ : 0 < factor c (place y i) 1 := lt_of_lt_of_le (by norm_num) h₃.1
        rw [bend_square c (place y i) h₄.ne']
        refine le_trans ?_ (le_max_left _ _)
        rw [div_le_iff₀ h₄]
        nlinarith [hyM i]
    · have hzy (i : ι) : δ' ≤ (bend c z 1-bend c (place y i) 1) ⬝ᵥ (bend c z 1-bend c (place y i) 1) := by
        have h₃ := hf₁ i hone
        have h₄ : 0 < factor c (place y i) 1 := lt_of_lt_of_le (by norm_num) h₃.1
        rw [bend_distance c z (place y i) hσ₀.ne' h₄.ne']
        refine (min_le_right _ _).trans ?_
        rw [div_le_div_iff₀ (by positivity) (mul_pos hσ₀ h₄),one_mul]
        have h₅ : factor c z 1*factor c (place y i) 1 ≤ (4*(β^2*(z ⬝ᵥ z)))*2 :=
          mul_le_mul (hσ.2.2.trans (by linarith)) h₃.2 h₄.le (by positivity)
        have h₆ := mul_le_mul_of_nonneg_right (hfar i) (by positivity : 0 ≤ 32*β^2)
        linarith
      rintro (_|i) (_|j) hij
      · exact (hij rfl).elim
      · exact hzy j
      · have h₃ := hzy i
        rw [← neg_sub,neg_dotProduct,dotProduct_neg,neg_neg] at h₃
        exact h₃
      · have h₃ := hf₁ i hone
        have h₄ := hf₁ j hone
        have h₅ : 0 < factor c (place y i) 1 := lt_of_lt_of_le (by norm_num) h₃.1
        have h₆ : 0 < factor c (place y j) 1 := lt_of_lt_of_le (by norm_num) h₄.1
        change δ' ≤ (bend c (place y i) 1-bend c (place y j) 1) ⬝ᵥ (bend c (place y i) 1-bend c (place y j) 1)
        rw [bend_distance c (place y i) (place y j) h₅.ne' h₆.ne']
        refine (min_le_left _ _).trans (div_le_div₀ ((sq_nonneg _).trans (square_lower _))
          ((hAM hy).2 i j fun h => hij (congrArg some h)) (mul_pos h₅ h₆) ?_)
        calc
          _ ≤ (2:ℝ)*2 := mul_le_mul h₃.2 h₄.2 h₆.le two_pos.le
          _ = 4 := by norm_num
  let w (p : Option ι) := flow D (l p) (u p)
  let g := (1+l none)^k
  have hg : 1 ≤ g := one_le_pow₀ (by linarith)
  have hg₀ : 0 < g := one_pos.trans_le hg
  let w' := Function.update w none (g⁻¹ • w none)
  have hw' : ‖w'‖ ≤ M₁ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
    cases p with
    | none =>
      change ‖Function.update w none (g⁻¹ • w none) none‖ ≤ _
      rw [Function.update_self,norm_smul,norm_inv,Real.norm_of_nonneg hg₀.le]
      have h₃ : ‖w none‖ ≤ C₁*g := by
        change ‖flow D (l none) (j (p (v none)))‖ ≤ _
        rw [← UniqueCFT.Rigidity.Ward.flow_intertwine hj]
        have h₄ := h₁ (l none)
        rw [abs_of_nonneg hl₀] at h₄
        refine (j.le_opNorm _).trans (le_trans (mul_le_mul_of_nonneg_left
          (((flow D₀ (l none)).le_opNorm _).trans (mul_le_mul_of_nonneg_right h₄
            (norm_nonneg _))) (norm_nonneg _)) ?_)
        calc
          ‖j‖*(B*g*‖p (v none)‖) = ‖j‖*B*‖p (v none)‖*g := by ring
          _ ≤ C₁*g := mul_le_mul_of_nonneg_right (le_max_left _ _) hg₀.le
      rw [inv_mul_le_iff₀ hg₀]
      refine h₃.trans ?_
      rw [mul_comm C₁ g]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC₁ (one_le_pow₀ one_le_two)) hg₀.le
    | some i =>
      change ‖Function.update w none (g⁻¹ • w none) (some i)‖ ≤ _
      rw [Function.update_of_ne (Option.some_ne_none i)]
      have h₃ := hC (l (some i)) (abs_le.mp (hl₁ i))
      refine ((flow D (l (some i))).le_opNorm _).trans (mul_le_mul h₃ (norm_le_pi_norm u (some i))
        (norm_nonneg _) ((norm_nonneg _).trans h₃) |>.trans ?_)
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hC₁ (one_le_pow₀ one_le_two))
  have hK : ‖K X w‖ ≤ g*C₀ := by
    have h₃ : w = Function.update w none (g • (g⁻¹ • w none)) := by
      rw [smul_inv_smul₀ hg₀.ne',Function.update_eq_self]
    rw [h₃,(hs X (roomy_region M' hδ' hX)).smul,norm_smul,Real.norm_of_nonneg hg₀.le]
    exact mul_le_mul_of_nonneg_left (h₀ X hX w' hw') hg₀.le
  have hgN : g ≤ C₂*N^(1/2:ℝ) := by
    refine (pow_le_pow_left₀ (by linarith) ?_ k).trans (h₂ N hN)
    have h₃ := Real.log_le_log hσ₀ hσ.2.2
    change 1+Real.log (factor c z 1) ≤ _
    linarith
  have hexp : Real.exp (-(3*∑ p, l p)) ≤ Real.exp (3*n)*N^(-3:ℝ) := by
    have h₃ : Real.log N ≤ l none := Real.log_le_log (by linarith) hσ.2.1
    have h₄ : -(n:ℝ) ≤ ∑ i, l (some i) := by
      have h₅ : ∑ _i : ι, (-1:ℝ) ≤ ∑ i, l (some i) := sum_le_sum fun i _ => (abs_le.mp (hl₁ i)).1
      rw [sum_const,card_univ,nsmul_eq_mul,mul_neg_one] at h₅
      exact h₅
    rw [Fintype.sum_option,Real.rpow_def_of_pos (by linarith),← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmain : ‖K x u‖ ≤ Real.exp (3*n)*(C₂*C₀)*N^(-(5/2):ℝ) := by
    rw [htrans,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul hexp (hK.trans (mul_le_mul_of_nonneg_right hgN hC₀)) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    have h₃ : N^(-3:ℝ)*N^(1/2:ℝ) = N^(-(5/2):ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      norm_num
    rw [← h₃]
    ring
  refine hmain.trans ?_
  have h₃ : N^(-(5/2):ℝ) ≤ (β*‖z‖)^(-5:ℝ) := by
    have h₄ : (β*‖z‖)^2 ≤ N := by
      rw [mul_pow]
      have := mul_le_mul_of_nonneg_left hz₂ (sq_nonneg β)
      dsimp only [N]
      linarith
    have h₅ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (β*‖z‖)^2) h₄ (by norm_num : (-(5/2):ℝ) ≤ 0)
    refine h₅.trans_eq ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
    norm_num
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hβ.le (norm_nonneg _),show (4:ℝ)+1 = 5 by norm_num,div_eq_mul_inv,
    ← Real.rpow_neg (norm_nonneg z)]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
