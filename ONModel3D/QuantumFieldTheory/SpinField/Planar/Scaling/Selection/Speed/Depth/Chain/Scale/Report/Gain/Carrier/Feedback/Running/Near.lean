module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recenter a two-moment comparison at the point of interest.
A fixed high moment is chosen before the root of the input radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory Reference
open Recovery.Letter (Word)
open Variation (shifted)
open Real (exp log)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {m k : ℕ} {D : Detector A X} {p q : ℕ → ℤ → Letters A}
    {F G : ℕ → ℤ → ∀ r, Word A r → ℝ} {γ₁ C₀ : ℝ}

def NearAt (q : Letters A) (v : ∀ r, Word A r → ℝ) (c d C : ℝ) (b : ℕ) : Prop :=
  ∃ u : ∀ r, Word A r → ℝ,
    Decays q 2 c (d^(-(b:ℝ))) v ∧ Decays q 2 c (d^(-(b:ℝ))) u ∧
    (∀ h : Homogeneous q, Modulo h 1 27 c (d^(-(b:ℝ))) v u) ∧ ‖summed q u‖ ≤ C*d

private theorem summed_small {q : Letters A} {u : ∀ r, Word A r → ℝ} {c R D : ℝ}
    (hc : 0 < c) (hu : Decays q 4 c D u)
    (h : ∀ M : ℕ, ∑ i ∈ range M, (1+(i:ℝ))^3*layer_size q 4 u i ≤ R) : ‖summed q u‖ ≤ R := by
  refine le_of_tendsto (Transport.summed_hasSum hc (k := 2) (by decide) hu).tendsto_sum_nat.norm
    (.of_forall fun M => (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans (h M)))
  exact (layer_norm (k := 2) (by decide) i).trans
    (le_mul_of_one_le_left lpNorm_nonneg
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))

private theorem center_power {s x : ℝ} {J : ℕ} (hJ : 1 ≤ J) (hs : 0 < s)
    (hx : s^2 ≤ x) :
    let κ := ((↑(4*J : ℕ)) : ℝ)⁻¹
    let d := (Real.sqrt s)^κ
    d^4 ≤ x^κ ∧ Real.sqrt s ≤ (x^κ)^J := by
  intro κ d
  have hd : d^4 ≤ x^κ := by
    unfold d
    rw [← Real.rpow_mul_natCast (Real.sqrt_nonneg _),mul_comm κ,
      Real.rpow_natCast_mul (Real.sqrt_nonneg _),show (4:ℕ) = 2*2 by rfl,
      pow_mul,Real.sq_sqrt hs.le]
    exact Real.rpow_le_rpow (sq_nonneg _) hx (by unfold κ; positivity)
  refine ⟨hd,?_⟩
  have he : d^(4*J) = Real.sqrt s :=
    Real.rpow_inv_natCast_pow (Real.sqrt_nonneg _) (by omega)
  rw [pow_mul] at he
  exact he.symm.trans_le (pow_le_pow_left₀ (by unfold d; positivity) hd _)

private theorem enlarge_budget {d y : ℝ} (hd : 0 < d) (h : d^4 ≤ y) (a : ℕ) :
    y^(-(a:ℝ)) ≤ d^(-((↑(4*a : ℕ)) : ℝ)) := by
  refine (Real.rpow_le_rpow_of_nonpos (pow_pos hd 4) h
    (neg_nonpos.mpr (Nat.cast_nonneg a))).trans_eq ?_
  rw [← Real.rpow_natCast_mul hd.le,Nat.cast_mul,mul_neg]

private theorem local_small {q : Letters A} {v u : ∀ r, Word A r → ℝ} {b : ℕ}
    {c y d C : ℝ} (hc : 0 < c) (hd : 0 < d) (hy : d^4 ≤ y)
    {hQ : Homogeneous q} (hv : Decays q 4 c (y^(-(b:ℝ))) v)
    (hu : Decays q 4 c (y^(-(b:ℝ))) u)
    (hm : Modulo hQ 2 27 c (y^(-(b:ℝ))) v u)
    (h : ∀ M : ℕ, ∑ i ∈ range M, (1+(i:ℝ))^3*layer_size q 4 u i ≤ C*d) :
    NearAt q v c d C (4*b) := by
  have hD := enlarge_budget hd hy b
  refine ⟨u,hv.mono (by decide) le_rfl hD,hu.mono (by decide) le_rfl hD,
    fun _ => ?_,summed_small hc hu h⟩
  obtain ⟨a,e,g,he,hg,h₁⟩ := hm
  exact ⟨a,e,g,he,fun i => (hg i).mono (by decide) le_rfl hD,h₁⟩

theorem Comparison.center (h : Comparison γ₁ C₀ 2 l w m D p q F G)
    (hw : Meet.PositiveScale l w)
    (hp : ∀ L, Meet.PositiveScale (Gain.sample l w m L) (price D p q)) :
    ∃ κ ∈ Set.Ioc (0:ℝ) 1, ∃ c > (0:ℝ), ∃ b : ℕ, ∀ a : ℕ, ∃ C ≥ (1:ℝ), ∀ L : ℝ,
      ∀ᶠ s in Gain.sample l w m L, near p q a C s →
      let d := (Real.sqrt s.2)^κ
      let n := s.1.1
      let i := s.1.2.val
      NearAt (q n i) (Relative.variation (p n i) (q n i) (F n i) (G n i)) c d C b := by
  obtain ⟨c,hc,D₀,_,b,J₀,B,h⟩ := h 1 one_pos 1 one_pos
  let J := J₀+1
  have hJ : 1 ≤ J := Nat.succ_pos _
  let κ := ((↑(4*J : ℕ)) : ℝ)⁻¹
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ' : κ ≤ 3/4 := by
    have h₁ : (4:ℝ) ≤ ((↑(4*J : ℕ)) : ℝ) := by exact_mod_cast (show 4 ≤ 4*J by omega)
    exact (inv_anti₀ (by norm_num) h₁).trans (by norm_num)
  have hκ₁ : κ ≤ 1 := hκ'.trans (by norm_num)
  refine ⟨κ,⟨hκ,hκ₁⟩,c,hc,4*b,?_⟩
  intro a
  obtain ⟨C,hC,hdet⟩ := detector_lipschitz D a
  let W := max 1 B
  have hW : 1 ≤ W := le_max_left _ _
  have hW₀ := zero_lt_one.trans_le hW
  refine ⟨2*W,by linarith only [hW],?_⟩
  intro L
  obtain ⟨R,hR,h⟩ := h κ ⟨hκ,hκ'⟩ J (Nat.le_succ J₀) W (le_max_right _ _) a L 0 1 one_pos
  have hy₀ : Tendsto (fun s => (price D p q s^κ)^((1:ℝ)/2)) (Gain.sample l w m L) (𝓝 0) := by
    simpa only [Real.zero_rpow hκ.ne',Real.zero_rpow (by norm_num : (1:ℝ)/2 ≠ 0)] using
      ((hp L).zero.rpow_const (Or.inr hκ.le)).rpow_const (p := (1:ℝ)/2) (Or.inr (by norm_num))
  have hsmall := hy₀.const_mul (R*2*(C+1)^κ)
  rw [mul_zero] at hsmall
  filter_upwards [h,(hp L).pos,(hp L).zero.eventually_le_const one_pos,
    (Gain.radius hw m L).pos,(Gain.radius hw m L).zero.eventually_le_const one_pos,
    hsmall.eventually_le_const one_pos] with s hs hx hx' hs₀ hs₁ hr hnear
  let y := price D p q s ^ κ
  let d := (Real.sqrt s.2)^κ
  have hy : 0 < y := Real.rpow_pos_of_pos hx _
  have hy' : y ≤ 1 := Real.rpow_le_one hx.le hx' hκ.le
  have hd : 0 < d := Real.rpow_pos_of_pos (Real.sqrt_pos_of_pos hs₀) _
  have hlog : 1 ≤ 1-log y := by linarith only [Real.log_nonpos hy.le hy']
  have ht : 1 ≤ 1-log s.2 := by linarith only [Real.log_nonpos hs₀.le hs₁]
  have ht₀ := zero_lt_one.trans_le ht
  have hfloor : s.2^2 ≤ price D p q s := le_add_of_nonneg_left (norm_nonneg _)
  obtain ⟨hd',hyJ⟩ := center_power hJ hs₀ hfloor
  have hcontrol : controls D p q (2*J) a κ W s := by
    intro j hj
    refine distance_raise hJ hy.le ((hnear j (hj.trans ?_)).trans hyJ)
    rw [show 2*W*(1-log s.2) = W*(2*(1-log s.2)) by ring]
    exact mul_le_mul_of_nonneg_left (Gain.time hs₀ hfloor) (zero_le_one.trans hW)
  have hx₂ : price D p q s ≤ (C+1)*Real.sqrt s.2 := by
    have h₀ := hnear 0 (by simp only [Int.natAbs_zero,Nat.cast_zero]; positivity)
    simp only [strong,add_zero] at h₀
    have hh : s.2^2 ≤ Real.sqrt s.2 := by
      have hs' : s.2^2 ≤ s.2 := by rw [sq]; exact mul_le_of_le_one_right hs₀.le hs₁
      exact hs'.trans (Real.le_sqrt_of_sq_le hs')
    rw [price,add_mul,one_mul]
    exact add_le_add ((hdet _ _).trans (mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hC))) hh
  have hy₂ : y ≤ (C+1)^κ*d := (Real.rpow_le_rpow hx.le hx₂ hκ.le).trans_eq
    (Real.mul_rpow (by positivity) (Real.sqrt_nonneg _))
  have hx₃ : ‖signal D p q s‖ ≤ y^(3/2:ℝ) := by
    have hκ₂ : κ*(3/2) ≤ 1 := by
      have h₁ : (4:ℝ) ≤ ((↑(4*J : ℕ)) : ℝ) := by exact_mod_cast (show 4 ≤ 4*J by omega)
      have hκ₀ : κ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) h₁
      linarith only [hκ₀]
    refine (show ‖signal D p q s‖ ≤ price D p q s from
      le_add_of_nonneg_right (sq_nonneg _)).trans ?_
    unfold y
    rw [← Real.rpow_mul hx.le]
    exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hx hx' hκ₂)
  have hscale : R*(‖signal D p q s‖+y^(3/2:ℝ)) ≤ 2*W*d := by
    have h₀ : y^(3/2:ℝ) = y^((1:ℝ)/2)*y := by
      rw [← Real.rpow_add_one hy.ne']
      norm_num
    calc
      _ ≤ R*(y^(3/2:ℝ)+y^(3/2:ℝ)) := mul_le_mul_of_nonneg_left (add_le_add hx₃ le_rfl) hR.le
      _ = R*2*y^((1:ℝ)/2)*y := by rw [h₀]; ring
      _ ≤ R*2*y^((1:ℝ)/2)*((C+1)^κ*d) := mul_le_mul_of_nonneg_left hy₂ (by positivity)
      _ = R*2*(C+1)^κ*y^((1:ℝ)/2)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr.trans (by linarith only [hW])) hd.le
  have ht' : ((1:ℕ):ℝ) ≤ max C₀ 1*(1-log y) := by
    rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) hlog
  obtain ⟨_,hg,hrep⟩ := (hs hcontrol).1 1 ht' 0
    (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using zero_le_one.trans hlog)
  obtain ⟨hv,u,hu,hmod,hB⟩ := hrep 0 one_pos
  simp only [shifted,stageLayers,Nat.cast_zero,add_zero,Int.natAbs_zero,mul_zero,Real.exp_zero,
    mul_one] at hv hu hmod hB
  exact local_small hc hd hd' hv hu hmod (fun n => (hB n).trans hscale)

theorem Comparison.nearBound (h : Comparison γ₁ C₀ 2 l w m D p q F G)
    (hw : Meet.PositiveScale l w) (hm : 0 < m)
    (hp : ∀ L, Meet.PositiveScale (Gain.sample l w m L) (price D p q)) :
    NearBound l w m p q F G := by
  obtain ⟨κ,hκ,c,hc,b,h⟩ := h.center hw hp
  refine ⟨κ,hκ,c,hc,b,?_⟩
  intro B hB a _
  obtain ⟨C,hC,h⟩ := h a
  refine ⟨B+C,hC.trans (le_add_of_nonneg_left hB.le),?_⟩
  intro L
  let L' := L+B*(2*(m:ℝ))
  obtain ⟨δ,hδ,ha⟩ := Gain.uniform (h L')
  have ht : Tendsto (fun s : Test w L => s.1.1) (Gain.sample l w m L) l :=
    tendsto_comap.comp (Gain.first l w m L)
  have hf : ∀ᶠ s in Gain.sample l w m L, w s.1.1 ^ (2*m) ≤ s.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  filter_upwards [ht.eventually (hw.pos.and ha),hf,(Gain.radius hw m L).pos,
    (Gain.radius hw m L).zero.eventually_le_const hδ] with s hs hf hs₀ hs₁ hnear j hj
  have htime : 1-log s.2 ≤ 2*(m:ℝ)*Meet.window w s.1.1 := by
    have hlog := Real.log_le_log (pow_pos hs.1 _) hf
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    unfold Meet.window
    linarith only [hlog,hm']
  have hpos : ((s.1.2.val+j).natAbs:ℝ) ≤ L'*Meet.window w s.1.1 := by
    refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
    rw [Nat.cast_add,show L' = L+B*(2*(m:ℝ)) from rfl,add_mul,mul_assoc B]
    exact add_le_add s.1.2.property (hj.trans (mul_le_mul_of_nonneg_left htime hB.le))
  let y : Test w L' := (⟨s.1.1,s.1.2.val+j,hpos⟩,s.2)
  have hy : near p q a C y := by
    intro i hi
    have hij : ((j+i).natAbs:ℝ) ≤ (B+C)*(1-log s.2) := by
      refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
      rw [Nat.cast_add,add_mul]
      exact add_le_add hj hi
    change strong 2 a p q s.1.1 (s.1.2.val+j+i) ≤ Real.sqrt s.2
    rw [add_assoc]
    exact hnear _ hij
  obtain ⟨u,hv,hu,hM,hb⟩ := hs.2 _ hpos s.2 hf hs₁ hy
  refine ⟨u,hv,hu,hM,hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
