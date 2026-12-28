module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.After
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Shift

/-!
# A finite four-point test for vanishing panel shortage

The normalized error is summable over all ordered panel tuples at
the given scale. Keeping coincident legs in the test also controls
the two-point factors. Only the full-clock graph is tested.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge Bridge.Chain Threshold
open StatisticalMechanics.PhaseDiagram XY
open Relative.Probe (frame)
open Long.Margin (bulk bulk_pos quad pairings frame_le)
open Arrival
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v : ℕ}

def tolerance (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) :=
  ((1 / ((v:ℝ)+1)) * bulk ν v ^ 2) / (5 * (32^3 * ((2:ℝ)^v)^3)^4)

theorem tolerance_pos (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) :
    0 < tolerance ν v := by
  have := bulk_pos hν v
  unfold tolerance
  positivity

def shortageDemand (ν : ProbabilityMeasure (SpinConfiguration 2)) : Demand :=
  fun v S => ∀ x ∈ frame S.o v, ∀ y ∈ frame S.o v, ∀ u ∈ frame S.o v, ∀ w ∈ frame S.o v,
    |XY.fourier S.graph.charge S.graph.coupling
      (evaluation (S.P x) * evaluation (S.P y) / (evaluation (S.P u) * evaluation (S.P w))) -
        fourPoint ν x y u w| ≤ tolerance ν v

private def four (S : Arrival) (i j k l : S.I) :=
  XY.fourier S.graph.charge S.graph.coupling
    (evaluation i * evaluation j / (evaluation k * evaluation l))

private theorem raw_four (S : Arrival) (D : Finset S.I) :
    Chain.raw S.graph (flat D) 2 1 = quad D (four S) := by
  simp only [Chain.raw,Sector.labelSum_succ,Sector.labelSum_zero,Chain.flat_sum,zero_add,quad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Sector.residual_one,XY.Current.monomial_mul,XY.Current.monomial_mul]
  simp only [XY.Current.monomial_single,pow_one]
  rw [mul_comm _ (evaluation i),mul_comm _ (evaluation k)]
  rfl

private theorem gap (S : Arrival) (D : Finset S.I) :
    quad D (fun i j k l =>
      response S.graph 1 i k * response S.graph 1 j l +
      response S.graph 1 i l * response S.graph 1 j k - four S i j k l) =
    2 * Chain.Projection.shortage S.graph (flat D) 1 := by
  rw [pairings,Chain.Projection.shortage,Chain.variance_flat,family,raw_four,mag]
  norm_num [Nat.factorial,Chain.row]
  ring

private theorem paired (hν : IsFreeBoundaryState betaChi ν) (h : shortageDemand ν v S)
    {x y u w : Site} (hx : x ∈ frame S.o v) (hy : y ∈ frame S.o v)
    (hu : u ∈ frame S.o v) (hw : w ∈ frame S.o v) :
    response S.graph 1 (S.P x) (S.P u) * response S.graph 1 (S.P y) (S.P w) ≤
      spinTwoPoint ν (u-x) * spinTwoPoint ν (w-y) + 2 * tolerance ν v := by
  have hp (a : Site) (ha : a ∈ frame S.o v) (b : Site) (hb : b ∈ frame S.o v) :
      response S.graph 1 (S.P a) (S.P b) - spinTwoPoint ν (b-a) ≤ tolerance ν v := by
    have he := (abs_le.mp (h b hb b hb a ha b hb)).2
    change XY.fourier _ _ (evaluation (S.P b) * evaluation (S.P b) /
      (evaluation (S.P a) * evaluation (S.P b))) -
      Dipole.corr ν (evaluation b * evaluation b / (evaluation a * evaluation b)) ≤ _ at he
    rw [mul_div_mul_right_eq_div,mul_div_mul_right_eq_div,Dipole.corr_dipole hν] at he
    rw [response_comm,response,Pi.one_apply,Pi.one_apply,Real.sqrt_one,one_mul,one_mul,
      Bridge.Graph.weaken_one]
    exact he
  have ht := (tolerance_pos hν v).le
  have hb : response S.graph 1 (S.P y) (S.P w) ≤ 1 := by
    simpa using response_le S.graph 1 (S.P y) (S.P w)
  have hc := mul_le_mul (hp x hx u hu) hb (response_nonneg ..) ht
  have hd : spinTwoPoint ν (u-x) ≤ 1 :=
    (le_abs_self _).trans (abs_spinTwoPoint_le_one ν _)
  have he := mul_le_mul (hp y hy w hw) hd (twoPoint_nonneg hν _) ht
  linarith only [hc,he]

theorem shortage_bound (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hS : S.Ready M v) (h : S.Wide (shortageDemand ν) v) :
    2 * Chain.Projection.shortage S.graph (flat (S.panel v)) 1 ≤
      quad (frame S.o v) (Bridge.deficit ν) + (1 / ((v:ℝ)+1)) * bulk ν v ^ 2 := by
  have hi : Set.InjOn S.P (frame S.o v) := fun x hx y hy he =>
    (hS.right _ (panel_subset hM hx)).symm.trans
      ((congrArg S.loc he).trans (hS.right _ (panel_subset hM hy)))
  have ht (x) (hx : x ∈ frame S.o v) (y) (hy : y ∈ frame S.o v)
      (u) (hu : u ∈ frame S.o v) (w) (hw : w ∈ frame S.o v) :
      response S.graph 1 (S.P x) (S.P u) * response S.graph 1 (S.P y) (S.P w) +
        response S.graph 1 (S.P x) (S.P w) * response S.graph 1 (S.P y) (S.P u) -
        four S (S.P x) (S.P y) (S.P u) (S.P w) ≤
        Bridge.deficit ν x y u w + 5 * tolerance ν v := by
    have he : -(tolerance ν v) ≤ four S (S.P x) (S.P y) (S.P u) (S.P w) -
        fourPoint ν x y u w := (abs_le.mp (h x hx y hy u hu w hw)).1
    rw [Bridge.deficit]
    linarith only [he, paired hν h hx hy hu hw, paired hν h hx hy hw hu]
  rw [← gap, hS.panel_eq hM]
  simp only [quad,Finset.sum_image hi]
  refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
    Finset.sum_le_sum fun u hu => Finset.sum_le_sum (ht x hx y hy u hu)).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Adaptive.frame_count]
  congr 1
  unfold tolerance
  field_simp

theorem shortage (hν : IsFreeBoundaryState betaChi ν) {P : ℕ → Prop}
    (hq : Long.Profile.Quiet ν P) {v : ℕ → ℕ} {S : ℕ → Arrival} {𝒰 : Filter ℕ}
    (hv : Tendsto v 𝒰 atTop) (hP : ∀ᶠ i in 𝒰, P (v i)) (hM : 16 ≤ M)
    (hS : ∀ i, (S i).Ready M (v i))
    (hs : ∀ i, (S i).Wide (shortageDemand ν) (v i)) :
    Shortage ν v S 𝒰 := by
  intro ε hε
  filter_upwards [hv.eventually (hq 0 16 (by decide) ε hε), hP,
    hv.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε)]
      with i hi hp he
  have h : quad (box (16*2^(v i))) (Bridge.deficit ν) / bulk ν (v i)^2 < ε := hi hp
  have h₁ := (frame_le hν (S i).o (v i)).trans
    ((div_lt_iff₀ (sq_pos_of_pos (bulk_pos hν (v i)))).mp h).le
  have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg (bulk ν (v i)))
  have ht := (shortage_bound hν hM (hS i) (hs i)).trans (add_le_add h₁ h₂)
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
