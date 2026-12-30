module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Power

/-! Compare a central test and both components of a remote dipole with their three wall predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Dose.Prediction (Clear)
open Detect (prediction)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open XY (evaluation)

/-- The two endpoints after any intended shift, in units of the largest allowed width. -/
structure Remote (T : ℕ) (a b : Site) : Prop where
  left : a ∈ box (1024*T)
  right : b ∈ box (1024*T)
  first : 16*(T:ℝ) ≤ ‖a‖
  second : 16*(T:ℝ) ≤ ‖b‖
  gap : 16*(T:ℝ) ≤ ‖a-b‖

theorem Remote.clear (h : Remote T a b) (hR : 0 < R) (hr : R ≤ T) :
    Clear ![0,a,b] ![R,T,T] Finset.univ := by
  have ht := hR.trans_le hr
  have hd (i j : Fin 3) (hij : i ≠ j) : 16*(T:ℝ) ≤ dist (![0,a,b] i) (![0,a,b] j) := by
    fin_cases i <;> fin_cases j <;>
      simp [dist_eq_norm] at hij ⊢
    · exact h.first
    · exact h.second
    · exact h.first
    · exact h.gap
    · exact h.second
    rw [norm_sub_rev]
    exact h.gap
  have hl (i : Fin 3) : 0 < ![R,T,T] i ∧ ((![R,T,T] i : ℕ):ℝ) ≤ (T:ℝ) := by
    fin_cases i <;> simp [hR,ht,hr]
  intro i _
  refine ⟨(hl i).1,fun j hij => lt_of_lt_of_le ?_ (hd i j hij)⟩
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht
  linarith only [(hl i).2,(hl j).2,hT]

private theorem leg_move (x : Site) (j : Fin 2) (σ : SpinConfiguration 2) :
    part (evaluation 0) j (moveSpin x σ) = (σ x).val j := by
  have he : (XY.point (σ x) : ℂ) = ((σ x).val 0 : ℂ) + (σ x).val 1 * Complex.I := rfl
  fin_cases j
  · change (XY.point (σ (x+0)) : ℂ).re = (σ x).val 0
    rw [add_zero,he]
    simp
  change (XY.point (σ (x+0)) : ℂ).im = (σ x).val 1
  rw [add_zero,he]
  simp

theorem Remote.component (h : Remote T a b) (hμ : Row β μ) (hC : 0 ≤ C)
    (hc : ∀ V, Insertion.Interior β V C μ) (hR : 0 < R) (hr : R ≤ T)
    {X : Observable} (hX : Continuous X) (hx : DependsOn X (box R : Set Site)) (j : Fin 2) :
    |∫ σ, X σ * (σ a).val j * (σ b).val j ∂μ.toMeasure| ≤
      C^3 * reach β T^2 * prediction β X R := by
  let f := part (evaluation 0) j
  let F : Fin 3 → Observable := ![X,f,f]
  let z : Fin 3 → Site := ![0,a,b]
  let r : Fin 3 → ℕ := ![R,T,T]
  let V := fun i => move (z i) (box (4*r i))
  have hf := continuous_part (evaluation 0) j
  have he : DependsOn f (box T : Set Site) :=
    (local_spin (mem_box_norm.mpr (by simp) : (0:Site) ∈ box T)).part j
  have hb (i) : IsBoundedObservable (F i) := by
    fin_cases i
    · exact .of_continuous hX
    · exact .of_continuous hf
    exact .of_continuous hf
  have hd (i) : DependsOn (F i) (box (r i) : Set Site) := by
    fin_cases i
    · exact hx
    · exact he
    exact he
  have hu := (hc (Finset.univ.biUnion V)).bound (F := F) (h.clear hR hr)
    (fun i => Finset.subset_biUnion_of_mem V (Finset.mem_univ i)) hb hd
  have h₀ (σ : SpinConfiguration 2) : moveSpin 0 σ = σ := by
    funext x
    change σ (0+x) = _
    rw [zero_add]
  simp only [Fin.prod_univ_three] at hu
  change |∫ σ, X (moveSpin 0 σ) * part (evaluation 0) j (moveSpin a σ) *
      part (evaluation 0) j (moveSpin b σ) ∂μ.toMeasure| ≤
    C * prediction β X R * (C * prediction β f T) * (C * prediction β f T) at hu
  simp only [leg_move,h₀] at hu
  have hp : prediction β f T ≤ reach β T :=
    (prediction_part β _ T j).trans (by simpa [reach] using size_power hμ.pos.le T 1)
  have hm := pow_le_pow_left₀ (Detect.prediction_nonneg (β := β) f T) hp 2
  refine hu.trans ?_
  exact (le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (Detect.prediction_nonneg _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
