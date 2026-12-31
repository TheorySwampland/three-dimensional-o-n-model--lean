module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Axis.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Axial.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! The one-component reading has exactly the real odd sector. Its value on another
real spin is half the corresponding dipole, also after a scalar insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local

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
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {s : Sequence ν} {β C B N δ ε : ℝ} {a b x y z : Site}
    {K R r T n J k : ℕ} {l : Observable → ℝ}

open Dose.Leg (realWord)
open QFTInfra.Foundation

def Isotropic (l : Observable → ℝ) : Prop :=
  ∀ U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ X : Observable, Continuous X →
    l (fun σ => X (rotateConfig U σ)) = l X

theorem mean_isotropic (hμ : Row β μ) : Isotropic (mean μ) := by
  intro U X hX
  unfold mean
  rw [← integral_map (rotateConfig U).measurable.aemeasurable hX.aestronglyMeasurable]
  change (∫ σ, X σ ∂(rotateLaw U μ).toMeasure) = _
  rw [rotate_free U hμ.free]

theorem dipole_rotated (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (x y : Site)
    (σ : SpinConfiguration 2) :
    cosine (dipole x y) (rotateConfig U σ) = cosine (dipole x y) σ := by
  have he (τ : SpinConfiguration 2) :
      cosine (dipole x y) τ = inner ℝ (τ x).val (τ y).val := by
    rw [XY.inner_eq]
    rfl
  rw [he,he]
  exact U.inner_map_map _ _

theorem response_isotropic (hμ : Row β μ) (a b : Site) (N : ℝ) :
    Isotropic (response μ a b N) := by
  intro U X hX
  have he := mean_isotropic hμ U _ (hX.mul (cosine (dipole a b)).continuous)
  simp only [mean,Pi.mul_apply,dipole_rotated] at he
  have hs := mean_isotropic hμ U X hX
  unfold mean at hs
  rw [response,response,outer,outer,he,hs]

theorem Isotropic.real (hi : Isotropic l) (hl : Reader β R l) (z y : Site) :
    Axial.RealPart (leg l z y) := by
  intro w hw t q
  let X : Observable := fun σ => Heat.Component.test t w.label q (moveSpin z σ) * (σ y).val 0
  have hX : Continuous X := by
    unfold X Heat.Component.test moveSpin
    exact (continuous_finsetProd _ fun i _ => by fun_prop).mul (by fun_prop)
  change l X = 0
  by_contra hn
  have h (s : Fin 2 → Bool) :
      (∏ i, Color.coeff s (w.label i)) * Color.coeff s 0 = 1 := by
    let U := Color.action (Equiv.refl _) s
    have he : (fun σ => X (rotateConfig U.symm σ)) =
        ((∏ i, Color.coeff s (w.label i)) * Color.coeff s 0) • X := by
      funext σ
      have hc (a : Site) (j : Fin 2) :
          (rotateConfig U.symm σ a).val j = Color.coeff s j * (σ a).val j :=
        Color.action_symm_apply (Equiv.refl _) s _ j
      have ht (i) : t * (rotateConfig U.symm σ (z+q i)).val (w.label i) =
          Color.coeff s (w.label i) * (t * (σ (z+q i)).val (w.label i)) := by rw [hc,mul_left_comm]
      have hp : Heat.Component.test t w.label q (moveSpin z (rotateConfig U.symm σ)) =
          (∏ i, Color.coeff s (w.label i)) * Heat.Component.test t w.label q (moveSpin z σ) := by
        rw [Heat.Component.test,Heat.Component.test,← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => ht i
      exact (congrArg₂ (· * ·) hp (hc y 0)).trans (mul_mul_mul_comm _ _ _ _)
    have hu := hi U.symm X hX
    rw [he,hl.smul _ _ hX] at hu
    exact mul_right_cancel₀ hn (hu.trans (one_mul _).symm)
  apply hw
  constructor
  · by_contra ho
    have hev : Even w.length := Nat.not_odd_iff_even.mp ho
    have hh := h (fun _ => false)
    norm_num [Color.coeff,Stress.direction,hev.neg_one_pow] at hh
  · simpa [Color.coeff,Stress.direction] using h ![true,false]

theorem Isotropic.pair (hi : Isotropic l) (hl : Reader β R l) (x y : Site)
    {Z : Observable} (hZ : Continuous Z)
    (hz : ∀ U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, ∀ σ, Z (rotateConfig U σ) = Z σ) :
    l (fun σ => (σ x).val 0 * Z σ * (σ y).val 0) =
      l (fun σ => cosine (dipole x y) σ * Z σ) / 2 := by
  let F (i : Fin 2) : Observable := fun σ => (σ x).val i * Z σ * (σ y).val i
  have hc (i) : Continuous (F i) := by
    have hu (a : Site) : Continuous (fun σ : SpinConfiguration 2 => (σ a).val i) := by fun_prop
    exact ((hu x).mul hZ).mul (hu y)
  let U := Color.action (Equiv.swap 0 1) (fun _ => true)
  have he : (fun σ => F 0 (rotateConfig U.symm σ)) = F 1 := by
    funext σ
    have hs (a : Site) : (rotateConfig U.symm σ a).val 0 = (σ a).val 1 := by
      exact (Color.action_symm_apply (Equiv.swap 0 1) (fun _ => true) (σ a).val 0).trans
        (by simp [Color.coeff,Stress.direction]; exact congrArg (σ a).val.ofLp (Equiv.swap_apply_left (0 : Fin (2:ℕ+)) 1))
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (hs x) (hz _ σ)) (hs y)
  have hh := hi U.symm _ (hc 0)
  rw [he] at hh
  have hf : (fun σ => cosine (dipole x y) σ * Z σ) = F 0 + F 1 := by
    funext σ
    have hd := Heat.Kernel.dot (x,y) σ
    rw [Heat.Kernel.realPair_eq,Fin.sum_univ_two] at hd
    change cosine (dipole x y) σ = (σ x).val 0 * (σ y).val 0 + (σ x).val 1 * (σ y).val 1 at hd
    rw [hd,add_mul]
    exact congrArg₂ (· + ·) (mul_right_comm ((σ x).val 0) ((σ y).val 0) (Z σ))
      (mul_right_comm ((σ x).val 1) ((σ y).val 1) (Z σ))
  change l (F 0) = _
  rw [hf,hl.add _ _ (hc 0) (hc 1),hh]
  ring

theorem Isotropic.leg_spin (hi : Isotropic l) (hl : Reader β R l) (z y u : Site) (t : ℝ) :
    leg l z y (fun σ => t * (σ u).val 0) =
      t * (l (cosine (dipole (z+u) y)) / 2) := by
  have hp := hi.pair hl (z+u) y (Z := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at hp
  let X : Observable := fun σ => (σ (z+u)).val 0 * (σ y).val 0
  have hX : Continuous X := by unfold X; fun_prop
  rw [← hp,← hl.smul t X hX]
  exact congrArg l (funext fun σ => mul_assoc t ((σ (z+u)).val 0) ((σ y).val 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local
end
