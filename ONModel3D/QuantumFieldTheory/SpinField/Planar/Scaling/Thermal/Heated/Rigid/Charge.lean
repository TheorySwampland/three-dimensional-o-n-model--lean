module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Bond

/-! Charges with separated local parts. The cosine of a product is a finite
sum of products of the two real parts, so a reading is bounded by the
product of the sizes of the parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube prediction Row)
open NonGaussian (betaChi)
open Heat (cosine)
open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {β : ℝ} {S R r : ℕ} {l : Observable → ℝ} {N C : ℝ} {u v : Charge Site}

/-- The angles of a configuration, read by a charge. -/
def turn (u : Charge Site) (σ : SpinConfiguration 2) : Circle := u fun x => point (σ x)

theorem continuous_turn (u : Charge Site) : Continuous (turn u) :=
  (map_continuous u).comp (continuous_pi fun x => point.continuous.comp (continuous_apply x))

/-- The two real parts of a charge. -/
def part (u : Charge Site) (j : Fin 2) (σ : SpinConfiguration 2) : ℝ :=
  if j = 0 then (turn u σ : ℂ).re else (turn u σ : ℂ).im

theorem continuous_part (u : Charge Site) (j : Fin 2) : Continuous (part u j) := by
  unfold part
  split
  · exact Complex.continuous_re.comp (continuous_subtypeVal.comp (continuous_turn u))
  exact Complex.continuous_im.comp (continuous_subtypeVal.comp (continuous_turn u))

theorem part_zero (u : Charge Site) : part u 0 = ⇑(cosine u) := rfl

theorem part_abs (u : Charge Site) (j : Fin 2) (σ : SpinConfiguration 2) : |part u j σ| ≤ 1 := by
  have h : ‖(turn u σ : ℂ)‖ = 1 := Circle.norm_coe _
  unfold part
  split
  · exact (Complex.abs_re_le_norm _).trans_eq h
  exact (Complex.abs_im_le_norm _).trans_eq h

/-- The size of a charge on a window is the larger prediction of its parts. -/
def size (β : ℝ) (u : Charge Site) (r : ℕ) : ℝ :=
  max (prediction β (part u 0) r) (prediction β (part u 1) r)

theorem size_nonneg (β : ℝ) (u : Charge Site) (r : ℕ) : 0 ≤ size β u r :=
  (Detect.prediction_nonneg _ _).trans (le_max_left _ _)

theorem prediction_part (β : ℝ) (u : Charge Site) (r : ℕ) (j : Fin 2) :
    prediction β (part u j) r ≤ size β u r := by
  fin_cases j
  · exact le_max_left _ _
  exact le_max_right _ _

theorem size_le_one (hr : 0 < r) (u : Charge Site) : size β u r ≤ 1 :=
  max_le (prediction_le_one hr (continuous_part u 0) (part_abs u 0))
    (prediction_le_one hr (continuous_part u 1) (part_abs u 1))

private def unit (j : Fin 2) : ℂ := if j = 0 then 1 else Complex.I

variable {I : Type} [Fintype I] [DecidableEq I]

private def sign (c : I → Fin 2) : ℝ := (∏ i, unit (c i)).re

omit [DecidableEq I] in
private theorem sign_abs (c : I → Fin 2) : |sign c| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_prod]
  refine prod_eq_one fun i _ => ?_
  unfold unit
  split <;> simp

private theorem expand (a : I → Charge Site) (σ : SpinConfiguration 2) :
    cosine (∏ i, a i) σ = ∑ c : I → Fin 2, sign c * ∏ i, part (a i) (c i) σ := by
  have h (i) : (turn (a i) σ : ℂ) = ∑ j : Fin 2, unit j * (part (a i) j σ : ℂ) := by
    simp only [Fin.sum_univ_two,unit,part,ite_true,one_mul,Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one,ite_false]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  have he : ((turn (∏ i, a i) σ : Circle) : ℂ) = ∏ i, (turn (a i) σ : ℂ) := by
    let ev : Charge Site →* ℂ := ⟨⟨fun q => (turn q σ : ℂ),rfl⟩,fun _ _ => rfl⟩
    exact map_prod ev a univ
  change ((turn (∏ i, a i) σ : Circle) : ℂ).re = _
  rw [he]
  simp only [h,Fintype.prod_sum,prod_mul_distrib,← Complex.ofReal_prod,Complex.re_sum,
    Complex.re_mul_ofReal,sign]

/-- The charge moved to another site. -/
def shifted (z : Site) (u : Charge Site) : Charge Site :=
  u.comp ⟨⟨⟨fun w x => w (z + x),rfl⟩,fun _ _ => rfl⟩,
    continuous_pi fun x => continuous_apply (z + x)⟩

theorem part_shifted (z : Site) (u : Charge Site) (j : Fin 2) (σ : SpinConfiguration 2) :
    part (shifted z u) j σ = part u j (moveSpin z σ) := rfl

/-- The charge reads only the spins of the box. -/
def Local (u : Charge Site) (r : ℕ) : Prop := DependsOn (turn u) (box r : Set Site)

theorem Local.part (h : Local u r) (j : Fin 2) :
    DependsOn (Rigid.part u j) (box r : Set Site) := fun σ τ he => by
  unfold Rigid.part
  rw [h he]

theorem Local.mono {s : ℕ} (h : Local u r) (hr : r ≤ s) : Local u s :=
  DependsOn.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hr)) h

theorem Local.mul (h : Local u r) (hv : Local v r) : Local (u * v) r :=
  fun _ _ he => congrArg₂ (· * ·) (h he) (hv he)

theorem Local.div (h : Local u r) (hv : Local v r) : Local (u / v) r :=
  fun _ _ he => congrArg₂ (· / ·) (h he) (hv he)

/-- A charge with separated parts and one more local factor. -/
theorem insert_bound : ∃ C : ℝ, 1 ≤ C ∧
    ∀ β ∈ Set.Icc 0 betaChi, ∀ (S R : ℕ) (l : Observable → ℝ) (N : ℝ), 0 < R → 0 ≤ N →
      Reader β S l → Bounded β l R N → ∀ (I : Type) [Fintype I] [DecidableEq I]
        (z : Option I → Site) (r : Option I → ℕ) (a : I → Charge Site) (H : Observable),
        Inside S R z r → (∀ i, Local (a i) (r (some i))) → Continuous H →
        DependsOn H (box (r none) : Set Site) →
        |l (fun σ => cosine (∏ i, shifted (z (some i)) (a i)) σ * H (moveSpin (z none) σ))| ≤
          N * (C * prediction β H (r none)) * ∏ i, C * size β (a i) (r (some i)) := by
  obtain ⟨C,hC,hb⟩ := pieces_bound
  refine ⟨2*C,by linarith,?_⟩
  intro β hβ S R l N hR hN hl hB I _ _ z r a H hz ha hH hd
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let F (c : I → Fin 2) (o : Option I) : Observable := o.elim H fun i => part (a i) (c i)
  have hF (c o) : Continuous (F c o) := by
    cases o
    · exact hH
    exact continuous_part _ _
  have hFd (c o) : DependsOn (F c o) (box (r o) : Set Site) := by
    cases o
    · exact hd
    exact (ha _).part _
  have he : (fun σ => cosine (∏ i, shifted (z (some i)) (a i)) σ * H (moveSpin (z none) σ)) =
      fun σ => ∑ c : I → Fin 2, sign c * ∏ o, F c o (moveSpin (z o) σ) := by
    funext σ
    rw [expand,sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [Fintype.prod_option]
    simp only [F,Option.elim,part_shifted]
    ring
  have hs := hl.sum univ sign (X := fun c σ => ∏ o, F c o (moveSpin (z o) σ)) fun c =>
    continuous_finsetProd _ fun o _ => (hF c o).comp (continuous_move _)
  rw [he,hs]
  let A := N * ((C * prediction β H (r none)) * ∏ i, C * size β (a i) (r (some i)))
  have hA (c : I → Fin 2) : |l (fun σ => ∏ o, F c o (moveSpin (z o) σ))| ≤ A := by
    refine (hb β hβ S R l N hR hN hl hB _ z r (F c) hz (hF c) (hFd c)).trans
      (mul_le_mul_of_nonneg_left ?_ hN)
    rw [Fintype.prod_option]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ =>
      mul_nonneg hC₀ (Detect.prediction_nonneg _ _)) fun i _ =>
        mul_le_mul_of_nonneg_left (prediction_part β (a i) _ (c i)) hC₀)
      (mul_nonneg hC₀ (Detect.prediction_nonneg _ _))
  have hp : 0 ≤ prediction β H (r none) := Detect.prediction_nonneg _ _
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => 0)
  calc
    _ ≤ ∑ c : I → Fin 2, A := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (sign_abs c)).trans (hA c))
    _ = N * (C * prediction β H (r none)) * ∏ i, 2 * C * size β (a i) (r (some i)) := by
      rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
      simp only [mul_assoc 2 C,prod_mul_distrib (f := fun _ => (2:ℝ)),prod_const,card_univ,A]
      push_cast
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ =>
        mul_nonneg (by positivity) (size_nonneg _ _ _))
      refine mul_le_mul_of_nonneg_left ?_ hN
      nlinarith only [mul_nonneg hC₀ hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
end
