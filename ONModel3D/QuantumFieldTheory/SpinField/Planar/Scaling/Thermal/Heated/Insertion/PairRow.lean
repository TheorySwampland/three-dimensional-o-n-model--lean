module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.FinCases

/-! The mirror pairing of one bond in a row, bounded by the critical unit
at the distance and a small multiple of the second moment of the bond. The
small factor comes from the support of the comparison table. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (Row)
open Dose.Prediction (Clear)
open Exterior.Forest (Spaced)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem far_norm (d : Fin 3) {h : ℕ} (hh : 1 ≤ h) (i : Fin 2) : ‖far d h i‖ ≤ 2 * (h:ℝ) := by
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hh
  fin_cases i
  · simp [far]
  by_cases hd : d = 2
  · simp only [far,hd,ite_eq_left,Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_fin_one,
      Pi.norm_single,Int.norm_eq_abs]
    push_cast
    rw [abs_of_nonneg (by linarith only [hh'])]
    linarith only
  simp [far,hd,Pi.norm_single,Int.norm_eq_abs]

private theorem far_dist (d : Fin 3) {h : ℕ} (hh : 1 ≤ h) :
    2 * (h:ℝ) - 1 ≤ dist (far d h 0) (far d h 1) := by
  have hh' : (1:ℝ) ≤ h := Nat.one_le_cast.mpr hh
  by_cases hd : d = 2
  · simp only [far,hd,ite_eq_left,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,dist_zero_left,Pi.norm_single,Int.norm_eq_abs]
    push_cast
    exact le_abs_self _
  simp [far,hd,dist_eq_norm,Pi.norm_single,Int.norm_eq_abs]

private theorem far_clear (d : Fin 3) {h : ℕ} (hh : 6 ≤ h) :
    Clear (far d h) (fun _ => h / 5) univ := by
  have hd := far_dist d (show 1 ≤ h by omega)
  have hb : 4 * ((h/5:ℕ):ℝ) + 4 * ((h/5:ℕ):ℝ) + 2 < 2 * h - 1 := by
    have : 4 * ((h/5:ℕ):ℝ) + 4 * ((h/5:ℕ):ℝ) + 2 + 1 < 2 * h := by
      exact_mod_cast (by omega : 4 * (h/5) + 4 * (h/5) + 2 + 1 < 2 * h)
    linarith only [this]
  intro i _
  refine ⟨by change 0 < h/5; omega,fun j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hb.trans_le hd
  · exact hb.trans_le (hd.trans_eq (dist_comm _ _))
  exact (hij rfl).elim

private theorem far_inside (d : Fin 3) {h : ℕ} (hh : 1 ≤ h) (i : Fin 2) :
    move (far d h i) (box (4 * (h/5))) ⊆ box (3*h) := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  refine mem_box_norm.mpr ((norm_add_le _ _).trans ((add_le_add (far_norm d hh i)
    (mem_box_norm.mp hu)).trans ?_))
  exact_mod_cast (by omega : 2*h + 4*(h/5) ≤ 3*h)

theorem mark_centered (hν : IsFreeBoundaryState betaChi ν)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) {M R : ℕ} (hR : 0 < R) (d : Fin 3) {x : Site}
    (hx : x ∈ box (M*R)) (σ : SpinConfiguration 2) :
    Dose.Forest.thermal ν (Unit.T ν) M R (x,d) σ = (Unit.p ν R)⁻¹ *
      ((readings ν (bondValue 2 (0,d)) - ∫ τ, bondValue 2 (0,d) τ ∂μ.toMeasure) -
        centered μ d (moveSpin x σ)) := by
  have ht := (NonGaussian.Threshold.reflected hν).1.stationary
  have he : (x,d) ∈ incidentBonds (box (M*R)) := mem_incident.mpr (.inl hx)
  have hr : readings ν (bondValue 2 (x,d)) = readings ν (bondValue 2 (0,d)) := by
    rw [readings_bondValue ht,readings_bondValue ht]
  have hs : centered μ d (moveSpin x σ) =
      bondValue 2 (x,d) σ - ∫ τ, bondValue 2 (0,d) τ ∂μ.toMeasure := by
    simp [centered,bondValue_apply,target,moveSpin]
  have hR' : (R:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hp := (Unit.p_pos hν R).ne'
  rw [Dose.Forest.thermal,ite_eq_left he,hr,hs,Unit.T]
  field_simp
  ring

variable {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

theorem pair_row {C D L k₁ : ℝ} {k₀ : ℕ} (hC : 1 ≤ C) (hD : 0 < D) (ht : Truncates C D)
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hk : 0 < k₁) (hf : Dose.Transport.Flow ν k₀ k₁) (hL : 0 ≤ L) {M : ℕ} (hM : 6 ≤ M) :
    ∃ G κ : ℝ, ∃ h₀ : ℕ, 0 < G ∧ 0 < κ ∧ κ ≤ 1 ∧ 6 ≤ h₀ ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc 0 L,
      ∀ μ : ProbabilityMeasure (SpinConfiguration 2), Row (temperature betaChi (Unit.T ν) n t) μ →
      ∀ (d : Fin 3) (h : ℕ), h₀ ≤ h → (h:ℝ) ≤ κ * n → ∀ A : ℝ,
        Factor (temperature betaChi (Unit.T ν) n t) (centered μ d) (h/5) A →
        ∫ σ, centered μ d σ * centered μ d (moveSpin (far d h 1) σ) ∂μ.toMeasure ≤
          G * Unit.p ν h ^ 2 + (D + D^2) * C^2 * (3 / (M:ℝ))^(1/2 : ℝ) * A^2 := by
  obtain ⟨hrow,htable,htr⟩ := ht
  obtain ⟨G,δ,hG,hδ,_,hpair⟩ := pair_bound hν hp hb hk hf M (d := 1/3) (by norm_num) (by norm_num)
  obtain ⟨κ,hκ,hκ',hdose⟩ := small_dose hν hp hb hL hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpair
  refine ⟨G,κ/4,max N 6,hG,by positivity,by linarith only [hκ,hκ'],le_max_right _ _,?_⟩
  intro n t ht μ hμ d h hh hhn A hA
  have hh₆ : 6 ≤ h := (le_max_right _ _).trans hh
  let R := 4*h
  have hR : 0 < R := by unfold R; omega
  have hRn : (R:ℝ) ≤ κ * n := by
    unfold R
    push_cast
    linarith only [hhn]
  obtain ⟨hs,he⟩ := hdose R n hR hRn t ht
  let s := t * (Unit.T ν R / Unit.T ν n)
  let b := temperature betaChi (Unit.T ν) n t
  let τ := Dose.table ν (Unit.T ν) M R s
  have hband : temperature betaChi (Unit.T ν) R s ∈ Set.Icc 0 betaChi := by
    rw [he]
    exact ⟨hμ.pos.le,hμ.le⟩
  have hτ : Interior b (box (4*(M*h))) C τ := by
    have hi := htable ν hν (Unit.T ν) M R s hband
    rw [he] at hi
    exact hi.mono (Cut.box_subset (le_of_eq (by unfold R; ring)))
  have hML : 2 * (3*h) ≤ M*h := by
    have := Nat.mul_le_mul_right h hM
    omega
  let e := (3 / (M:ℝ))^(1/2 : ℝ)
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have heq : (((3*h:ℕ):ℝ) / (M*h:ℕ))^(1/2 : ℝ) = e := by
    unfold e
    congr 1
    push_cast
    field_simp
  have he₀ : 0 ≤ e := by unfold e; positivity
  have he₁ : e ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hM').mpr
    (by exact_mod_cast (by omega : 3 ≤ M))) (by norm_num)
  let X (i : Fin 2) : Observable := fun σ => centered μ d (moveSpin (far d h i) σ)
  have hX (i) : Continuous (X i) := (centered_continuous μ d).comp (continuous_shift (far d h i))
  -- the product and the two single factors
  have h₂ := htr b μ hμ τ (3*h) (M*h) hτ (by omega) hML (far d h) (fun _ => h/5)
    (fun _ => centered μ d) (fun _ => A) (far_clear d hh₆) (far_inside d (by omega)) (fun _ => hA)
  simp only [Fin.prod_univ_two] at h₂
  rw [heq] at h₂
  have h₁ (i : Fin 2) : |∫ σ, X i σ ∂τ.toMeasure| ≤ D * (e * (C*A)) := by
    have hh := htr b μ hμ τ (3*h) (M*h) hτ (by omega) hML (I := Unit) (fun _ => far d h i)
      (fun _ => h/5) (fun _ => centered μ d) (fun _ => A)
      (fun _ _ => ⟨by change 0 < h/5; omega,fun _ hn => (hn (Subsingleton.elim _ _)).elim⟩)
      (fun _ => far_inside d (by omega) i) (fun _ => hA)
    simp only [univ_unique,prod_singleton] at hh
    rw [heq] at hh
    have hz : ∫ σ, centered μ d (moveSpin (far d h i) σ) ∂μ.toMeasure = 0 :=
      (hμ.integral_translate (far d h i) (centered_continuous μ d).measurable).trans
        (centered_mean μ d)
    rwa [hz,sub_zero] at hh
  -- the covariance in the table
  let z (i : Fin 2) : LatticeBond := (far d h i,d)
  have hin (i) : far d h i ∈ box R := mem_box_norm.mpr ((far_norm d (by omega) i).trans (by
    unfold R
    push_cast
    linarith only [hh']))
  have hspace : Spaced R (1/3) z := by
    refine ⟨hin,fun i j hij => ?_⟩
    have hd := far_dist d (show 1 ≤ h by omega)
    rw [dist_eq_norm] at hd
    have hR' : 1/3 * (R:ℝ) ≤ 2 * h - 1 := by
      have : (6:ℝ) ≤ h := by exact_mod_cast hh₆
      unfold R
      push_cast
      linarith only [this]
    refine hR'.trans ?_
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.trans_eq (norm_sub_rev _ _)
    exact (hij rfl).elim
  have hcov := hN R ((le_max_left _ _).trans (hh.trans (by unfold R; omega))) z hspace s hs
  have hin' (i) : far d h i ∈ box (M*R) := Cut.box_subset (Nat.le_mul_of_pos_left _ (by omega)) (hin i)
  have hmark (i) (σ) := mark_centered hν μ (M := M) hR d (hin' i) σ
  simp only [z] at hcov
  simp only [hmark] at hcov
  rw [affine_covariance τ (hX 0) (hX 1),abs_mul,abs_of_nonneg (sq_nonneg _),inv_pow,
    inv_mul_le_iff₀ (pow_pos (Unit.p_pos hν R) 2)] at hcov
  have hmono : Unit.p ν R ^ 2 ≤ Unit.p ν h ^ 2 := pow_le_pow_left₀ (Unit.p_nonneg _ _)
    (Unit.p_antitone hν (by unfold R; omega)) 2
  have hcov' := (le_abs_self _).trans (hcov.trans (mul_le_mul_of_nonneg_right hmono hG.le))
  have hprod := mul_le_mul (h₁ 0) (h₁ 1) (abs_nonneg _)
    ((abs_nonneg _).trans (h₁ 0))
  rw [← abs_mul] at hprod
  have hprod' := (le_abs_self _).trans hprod
  have hz₀ (σ : SpinConfiguration 2) : centered μ d (moveSpin (far d h 0) σ) = centered μ d σ := by
    have hf : far d h 0 = 0 := rfl
    rw [hf]
    exact congrArg (centered μ d) (funext fun x => congrArg σ (zero_add x))
  simp only [hz₀] at h₂
  have hdiff := (abs_le.mp h₂).1
  have hXY : ∫ σ, X 0 σ * X 1 σ ∂τ.toMeasure =
      ∫ σ, centered μ d σ * centered μ d (moveSpin (far d h 1) σ) ∂τ.toMeasure := by
    simp only [X,hz₀]
  rw [hXY] at hcov'
  have hee : e^2 ≤ e := by
    rw [sq]
    exact mul_le_of_le_one_left he₀ he₁
  have hlast : D * (e * (C*A)) * (D * (e * (C*A))) ≤ D^2 * C^2 * e * A^2 := by
    calc
      _ = D^2 * C^2 * A^2 * e^2 := by ring
      _ ≤ D^2 * C^2 * A^2 * e := mul_le_mul_of_nonneg_left hee (by positivity)
      _ = _ := by ring
  change _ ≤ G * Unit.p ν h ^ 2 + (D + D^2) * C^2 * e * A^2
  nlinarith only [hcov',hprod',hdiff,hlast]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
