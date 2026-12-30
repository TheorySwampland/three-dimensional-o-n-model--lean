module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Common
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Intersection.Projection.Real

/-! Both sides use the same row temperature and the same finite
record. The subspace of common readings uses bounded coefficients,
while the larger subspace allows square-integrable coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection

open Critical (Spacing)
open Filter
open Equator.Loop.Time.Light
open Equator.Contact.Outer.Multiply
open Planar.Recovery.Plane.Hole (Reading)
open Law (Words root)
open scoped Topology

export Planar.Recovery.Plane.Arm.Intersection (H Coeff ignores ops closed applied swap)

variable (β : ℕ → Length.Band) (V : Ultrafilter Index) (a : ℕ → Spacing)
    (X Y : Set ℂ) (hd : Disjoint X Y)

/-- Coefficients representing the side that omits D. -/
def slots (D : Set ℂ) : Set (H V) :=
  {x | ∃ (ξ : Ultra.sections Wave.Layer) (f : Coeff),
    (∀ᶠ p in V, ignores a D p (f p) ∧
      ∀ w, ξ.val p w = f p w * (root β a X Y hd).val p w) ∧
    Ultra.vector V ξ = x}

def wide (S T : Set (ℕ → Reading)) : Submodule ℂ (H V) :=
  closed (applied (ops V T) (applied (ops V S) (slots β V a X Y hd (X ∪ Y))))

def common : Set (H V) :=
  {x | ∃ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1),
    Law.Outside V a (X ∪ Y) f ∧
      Law.op V f hf (Ultra.vector V (root β a X Y hd)) = x}

def bounded (S T : Set (ℕ → Reading)) : Submodule ℂ (H V) :=
  closed (applied (ops V T) (applied (ops V S) (common β V a X Y hd)))

/-- A uniform estimate for the mass of common-record events. -/
def Controlled (x : H V) : Prop :=
  ∃ C : ℝ, ∀ (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1),
    Law.Outside V a (X ∪ Y) f →
    ‖Law.op V f hf x‖ ≤ C * ‖Law.op V f hf (Ultra.vector V (root β a X Y hd))‖

theorem controlled_common {x : H V} (hx : x ∈ common β V a X Y hd) :
    Controlled β V a X Y hd x := by
  obtain ⟨f,hf,_,rfl⟩ := hx
  refine ⟨1,fun g hg _ => ?_⟩
  rw [swap (Law.op_commute V g f hg hf)]
  exact ((Law.op V f hf).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (Law.norm_op V f hf) (norm_nonneg _))

theorem Controlled.read {β : ℕ → Length.Band} {V : Ultrafilter Index} {a : ℕ → Spacing}
    {X Y : Set ℂ} {hd : Disjoint X Y} {x : H V}
    (h : Controlled β V a X Y hd x) (b : ℕ → Reading) :
    Controlled β V a X Y hd (Magnetic.op V b x) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun f hf hfo => ?_⟩
  rw [swap (Law.op_read V f hf b)]
  exact ((Magnetic.op V b).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (Reading.norm_operator_multiplier b V)).trans
      (hC f hf hfo))

theorem controlled_all (S T : Set (ℕ → Reading)) :
    applied (ops V T) (applied (ops V S) (common β V a X Y hd)) ⊆
      {x | Controlled β V a X Y hd x} := by
  rintro _ ⟨_,⟨b,_,rfl⟩,_,⟨_,⟨c,_,rfl⟩,x,hx,rfl⟩,rfl⟩
  exact ((controlled_common β V a X Y hd hx).read c).read b

open Equator.Plane (data)
open Equator.Loop.Time.Light.Wave (rest)
open Planar.Recovery.Plane.Arm.Intersection (split_project_real)

set_option maxHeartbeats 600000 in
theorem project (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y) (p : Index)
    (f : Law.Words p → ℂ)
    (hf : ∀ x y, rest (Law.bits a X p) x = rest (Law.bits a X p) y → f x = f y) :
    ∃ z : Law.Words p → ℂ,
      (∀ x y, rest (Law.bits a (X ∪ Y) p) x = rest (Law.bits a (X ∪ Y) p) y → z x = z y) ∧
      (∑ w, Law.reference β a X Y p w * ‖z w‖^2) ≤ (∑ w, Law.reference β a X Y p w * ‖f w‖^2) ∧
      ∀ g : Law.Words p → ℂ,
        (∀ x y, rest (Law.bits a Y p) x = rest (Law.bits a Y p) y → g x = g y) →
        (∑ w, (Law.reference β a X Y p w : ℂ) * (g w * f w)) =
          ∑ w, (Law.reference β a X Y p w : ℂ) * (g w * z w) := by
  let μ := data (sample (β p.1) p.2.1)
  have hX := Law.bits_le a X p
  have hY := Law.bits_le a Y p
  have hXY := Law.bits_disjoint a X Y p hd
  obtain ⟨r,hr,hr₂,hrg⟩ := split_project_real μ hX hY hXY
    (fun w => (f w).re) (fun x y he => congrArg Complex.re (hf x y he))
  obtain ⟨s,hs,hs₂,hsg⟩ := split_project_real μ hX hY hXY
    (fun w => (f w).im) (fun x y he => congrArg Complex.im (hf x y he))
  let z (w : Law.Words p) : ℂ := ⟨r w,s w⟩
  refine ⟨z,?_ ,?_ ,?_⟩
  · intro x y he
    rw [Law.bits_union a X Y p] at he
    exact Complex.ext (hr x y he) (hs x y he)
  · simp_rw [Complex.sq_norm,Complex.normSq_apply,← pow_two,mul_add,Finset.sum_add_distrib]
    exact add_le_add hr₂ hs₂
  · intro g hg
    have hgr x y he := congrArg Complex.re (hg x y he)
    have hgi x y he := congrArg Complex.im (hg x y he)
    apply Complex.ext
    · change Complex.reCLM _ = Complex.reCLM _
      simp only [map_sum, Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero]
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (hrg (fun w => (g w).re) hgr) (hsg (fun w => (g w).im) hgi)
    · change Complex.imCLM _ = Complex.imCLM _
      simp only [map_sum, Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (hsg (fun w => (g w).re) hgr) (hrg (fun w => (g w).im) hgi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Intersection
end
