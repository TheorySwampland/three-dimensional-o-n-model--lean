module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Pulse
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample

/-! The antipodal test has a uniformly bounded predictor on its
own wall, regardless of the row used to compute that predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


open Finset
open Dose.Prediction (Clear)
open Heated.Insertion (walls)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

private def pair (k : ℕ) : Fin 2 → Site := ![east k,-east k]

private theorem clear (hk : 8 ≤ k) : Clear (pair k) (fun _ => k/8) univ := by
  have hh : 4 * ((k/8:ℕ):ℝ) + 4 * ((k/8:ℕ):ℝ) + 2 < dist (east k) (-east k) := by
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ 0)
    simp only [Pi.sub_apply,Pi.neg_apply,Int.norm_eq_abs,east,Pi.single_eq_same,Int.cast_sub,
      Int.cast_neg,Int.cast_natCast]
    exact lt_of_lt_of_le (by
      rw [sub_neg_eq_add]
      exact_mod_cast (show 4 * (k/8) + 4 * (k/8) + 2 < k+k by omega)) (le_abs_self _)
  intro i _
  refine ⟨show 0 < k/8 by omega,fun j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hh
  · exact hh.trans_eq (dist_comm _ _)
  exact (hij rfl).elim

private theorem fits (j : Fin 2) :
    move (pair k j) (box (k/8-1)) ⊆ box (pitch k-1) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
  have hn : ‖pair k j‖ = (k:ℝ) := by fin_cases j <;> simp [pair,east_norm]
  refine mem_box_norm.mpr ((norm_add_le _ _).trans ((add_le_add hn.le (mem_box_norm.mp hz)).trans ?_))
  exact_mod_cast (show k + (k/8-1) ≤ pitch k - 1 by unfold pitch; omega)

private theorem local_spin (hk : 8 ≤ k) (j : Fin 2)
    (h : ∀ σ, |Detect.gibbsAverage β (box (k/8-1))
      (Heated.Exterior.spin ν S p (pitch k) (pitch_pos k) j) σ| ≤ A)
    (σ : SpinConfiguration 2) :
    |Detect.gibbsAverage β (box (pitch k-1)) (fun τ =>
      gain ν S p k * ((τ (east k)).val j * (τ (-east k)).val j)) σ| ≤ A^2 := by
  let F (_ : Fin 2) := Heated.Exterior.spin ν S p (pitch k) (pitch_pos k) j
  have hc (i) : Continuous (F i) := by unfold F Heated.Exterior.spin; fun_prop
  have hd (i) : DependsOn (F i) (box (k/8) : Set Site) := by
    intro τ ζ he
    simp only [F,Heated.Exterior.spin,he 0 (mem_box_norm.mpr (by simp))]
  let X : Observable := fun τ => ∏ i, F i (moveSpin (pair k i) τ)
  have he : (fun τ : SpinConfiguration 2 =>
      gain ν S p k * ((τ (east k)).val j * (τ (-east k)).val j)) = X := by
    funext τ
    simp [X,Fin.prod_univ_two,F,Heated.Exterior.spin,pair,moveSpin,gain]
    ring
  let l := fun Y => Detect.gibbsAverage β (box (pitch k-1)) Y σ
  have hl : Reader β (pitch k-1) l := Horizon.Scale.gibbs_reader _ _ _
  rw [he]
  change |l (fun τ => ∏ i, F i (moveSpin (pair k i) τ))| ≤ _
  rw [hl.walls (clear hk) fits hc hd univ]
  have hu (τ : SpinConfiguration 2) :
      |∏ i, walls β (fun _ => k/8) F univ i (moveSpin (pair k i) τ)| ≤ A^2 := by
    rw [Fin.prod_univ_two,abs_mul,sq]
    simp only [walls,mem_univ,ite_true]
    exact mul_le_mul (h _) (h _) (abs_nonneg _) ((abs_nonneg _).trans (h τ))
  unfold l Detect.gibbsAverage
  simpa only [probReal_univ,mul_one,Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := (updateLaw β (box (pitch k-1)) σ).toMeasure)
      (f := fun τ => ∏ i, walls β (fun _ => k/8) F univ i (moveSpin (pair k i) τ))
      (C := A^2) (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (hu τ))

theorem local_bound (b : Base ν S hS p) :
    ∃ A > (0:ℝ), ∀ᶠ k in atTop, ∀ β μ, Row β μ → ∀ σ,
      |Detect.gibbsAverage β (box (pitch k-1)) (gain ν S p k • pulse k) σ| ≤ A := by
  obtain ⟨A,hA,h⟩ := Heated.Insertion.arm_fraction b.free hS b.nonzero b.oneArm
    (by norm_num : (0:ℝ) < 1/40) (by norm_num)
  refine ⟨2*A^2,by positivity,?_⟩
  filter_upwards [pitch_late.eventually h,eventually_ge_atTop 16] with k hi hk β μ hμ σ
  have hh : 1/40 * (pitch k:ℝ) ≤ ((k/8:ℕ):ℝ) := by
    rw [one_div,inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 40)]
    exact_mod_cast (show pitch k ≤ 40*(k/8) by unfold pitch; omega)
  let X := fun j : Fin 2 => fun τ : SpinConfiguration 2 =>
    (τ (east k)).val j * (τ (-east k)).val j
  have hx (j) : Continuous (X j) := by unfold X; fun_prop
  have he : gain ν S p k • pulse k =
      fun τ => ∑ j, gain ν S p k * X j τ := by
    funext τ
    simp only [Pi.smul_apply,smul_eq_mul,pulse_sum,mul_sum]
    rfl
  have hl := Horizon.Scale.gibbs_reader β (pitch k-1) σ
  rw [he,hl.sum univ (fun _ => gain ν S p k) hx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => A^2) (fun j _ => ?_)).trans_eq (by simp)
  rw [← hl.smul _ _ (hx j)]
  refine local_spin (by omega) j (fun τ => ?_) σ
  have hz : (0 : Site) ∈ box (k/8-1) := mem_box_norm.mpr (by simp)
  refine (Heated.Insertion.spin_wall hμ.pos.le (pitch_pos k) j τ).trans ?_
  apply le_of_sq_le_sq _ hA.le
  have hn := Dose.arm_nonneg hμ.pos.le hz
  have hm := Dose.arm_mono hμ.pos.le hμ.le hz
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hm 2) (sq_nonneg _)).trans
    (hi (pitch_pos k) _ hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
