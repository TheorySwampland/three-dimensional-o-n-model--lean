module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Extend
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Extend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-coordinate strip is a slice of the uniform Euclidean
tube. The translated nodes use a fixed integer clock gap and the
actual two-site lattice displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Equator.Loop.Time.Lower
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

open Length (Band)
open Surface.Plane.Cone (spatial)
open Corner (Triple Tube node tangent rescale rescale_node rescale_room across_position)

variable (β : Band) {ε η R g H p a : ℝ} {N k : ℕ}

/-- Axial analytic interpolation with a common error rate on the plane. -/
def Line (ε η : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x y : Whole β, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, (1+ε)*|z.im| ≤ k → ‖f z‖ ≤ 1) ∧
      ∀ j : ℤ, ‖f j - inner ℂ x
        (spatial β (Pi.single (1:Fin 3) j) (by simp) ((forward β ^ k) y))‖ ≤
          Real.exp (-(k:ℝ)*η)

theorem line (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ ∀ β : Band, Line β ε η := by
  obtain ⟨d,hd,hfull⟩ := full (lt_add_of_pos_right (1:ℝ) hε)
  refine ⟨d,hd,fun β m x y hx hy => ?_⟩
  obtain ⟨F,hF,h⟩ := hfull β x y hx hy
  refine ⟨fun z => F ((m:ℂ),0,z),hF.entire.comp (by fun_prop),fun z hz => hF.bound _ _ _ ?_,?_⟩
  · simpa [Corner.Room,Real.sqrt_sq_eq_abs] using hz
  intro j
  have he := h (Sharp.displacement m j) (by simp)
  simpa only [Sharp.displacement_time,Sharp.displacement_first,Sharp.displacement_second,
    Sharp.displacement_space,Int.toNat_natCast,Int.cast_natCast,Int.cast_zero] using he

theorem strip (h : Line β ε η) (hε : 0 < ε) (hη : 0 < η)
    (hR : 0 < R) (hH : (1+ε)*H ≤ g) {k : ℕ} (hk : 2*g*R ≤ (k:ℝ))
    {x y : Whole β} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ 1) ∧
      ∀ j : ℤ, ‖f (((j:ℝ)*R⁻¹:ℝ):ℂ) - inner ℂ x
        (spatial β (Pi.single (1:Fin 3) (-2*j)) (by simp) ((forward β ^ k) y))‖ ≤
          Real.exp (-(2*g*η)*R) := by
  obtain ⟨f,hf,hb,he⟩ := h k x y hx hy
  refine ⟨fun z => f (((-2*R:ℝ):ℂ)*z),
    hf.comp (differentiable_const _ |>.mul differentiable_id),fun z hz => ?_,fun j => ?_⟩
  · apply hb
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
      neg_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*R)]
    calc
      _ = 2*((1+ε)*|z.im|)*R := by ring
      _ ≤ 2*g*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hH)
          (by norm_num)) hR.le
      _ ≤ k := hk
  · have hj : ((-2*R:ℝ):ℂ) * (((j:ℝ)*R⁻¹:ℝ):ℂ) = ((-2*j:ℤ):ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    simp only [hj]
    apply (he _).trans
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hk hη.le]
theorem extend (h : Full β p η) (hη : 0 < η) (hN : 0 < N)
    (hk : 2*a*(N:ℝ) ≤ k) (b : ℝ) {x y : Whole β} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ F : Triple → ℂ, Tube p F ∧
      ∀ (i j : ℕ) (l : ℤ), ‖F (node a b N i j l) - inner ℂ x
        (spatial β (tangent j l) (by simp) ((forward β ^ (k+2*i)) y))‖ ≤
          Real.exp (-(2*a*η)*(N:ℝ)) := by
  obtain ⟨f,hf,he⟩ := h x y hx hy
  refine ⟨f ∘ rescale a b k N,⟨hf.entire.comp (by unfold rescale; fun_prop),?_⟩,?_⟩
  · exact fun _ _ _ hu => hf.bound _ _ _ (rescale_room hk b hu)
  intro i j l
  have hv : Corner.position k i j l 0 = ((k+2*i:ℕ):ℤ) := by simp [Corner.position]
  have hm := he (Corner.position k i j l) (by rw [hv]; omega)
  rw [Function.comp_apply,rescale_node a b hN]
  simp only [across_position,hv,Int.toNat_natCast,Int.cast_natCast] at hm
  rw [hv,Int.cast_natCast]
  apply hm.trans
  rw [Real.exp_le_exp,Nat.cast_add]
  have ht : 0 ≤ ((2*i:ℕ):ℝ) := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (hk.trans (le_add_of_nonneg_right ht)) hη.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
