module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Killing.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Cutoff

/-!
# Linear operations on Killing fields and their data at the origin
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing

open QFTInfra.Foundation QFTInfra.CFT
open scoped ContDiff


variable {V U : Point 2 → Point 2}

theorem jac_add (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    (x : Point 2) (a b : Fin 3) :
    jac (V + U) x a b = jac V x a b + jac U x a b :=
  along_add (contDiff_pi.mp hV a) (contDiff_pi.mp hU a) b x

theorem jac_smul (hV : ContDiff ℝ ∞ V) (r : ℝ) (x : Point 2) (a b : Fin 3) :
    jac (r • V) x a b = r * jac V x a b :=
  along_mul (contDiff_pi.mp hV a) r b x

theorem add (hk : Killing V) (hl : Killing U) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) :
    Killing (V + U) := by
  intro x
  obtain ⟨d,h⟩ := hk x
  obtain ⟨e,g⟩ := hl x
  refine ⟨d+e,fun a b => ?_⟩
  rw [jac_add hV hU,jac_add hV hU,add_add_add_comm,h,g]
  split <;> simp

theorem smul (hk : Killing V) (hV : ContDiff ℝ ∞ V) (r : ℝ) : Killing (r • V) := by
  intro x
  obtain ⟨d,h⟩ := hk x
  refine ⟨r*d,fun a b => ?_⟩
  rw [jac_smul hV,jac_smul hV,← mul_add,h]
  split <;> simp

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

/-- A field obeying the predicate realizes the prescribed value,
Jacobian and rate gradient. -/
def Realizes (P : (Point 2 → Point 2) → Prop) (u : Point 2) (A : Matrix3) (w : Point 2) : Prop :=
  ∃ U, P U ∧ Killing U ∧ ContDiff ℝ ∞ U ∧ U 0 = u ∧
    (∀ a b, jac U 0 a b = A a b) ∧ ∀ a, along a (rate U) 0 = w a

namespace Realizes

variable {P : (Point 2 → Point 2) → Prop} {u v w t : Point 2} {A B : Matrix3}

theorem add (ha : ∀ U V, P U → P V → P (U + V)) (h : Realizes P u A w)
    (g : Realizes P v B t) : Realizes P (u+v) (A+B) (w+t) := by
  obtain ⟨V,hp,hk,hV,h₀,h₁,h₂⟩ := h
  obtain ⟨U,ht,hl,hU,g₀,g₁,g₂⟩ := g
  refine ⟨V+U,ha _ _ hp ht,hk.add hl hV hU,hV.add hU,?_,?_,?_⟩
  · rw [Pi.add_apply,h₀,g₀]
  · intro a b
    rw [jac_add hV hU,h₁,g₁,Matrix.add_apply]
  · intro a
    have he : rate (V+U) = fun x => rate V x + rate U x :=
      funext fun x => jac_add hV hU x 0 0
    rw [he,along_add (smooth_rate hV) (smooth_rate hU),h₂,g₂,Pi.add_apply]

theorem scale (hs : ∀ (r : ℝ) U, P U → P (r • U)) (r : ℝ)
    (h : Realizes P u A w) : Realizes P (r • u) (r • A) (r • w) := by
  obtain ⟨V,hp,hk,hV,h₀,h₁,h₂⟩ := h
  refine ⟨r • V,hs _ _ hp,hk.smul hV r,contDiff_const.smul hV,?_,?_,?_⟩
  · rw [Pi.smul_apply,h₀]
  · intro a b
    rw [jac_smul hV,h₁,Matrix.smul_apply,smul_eq_mul]
  · intro a
    have he : rate (r • V) = fun x => r * rate V x :=
      funext fun x => jac_smul hV r x 0 0
    rw [he,along_mul (smooth_rate hV),h₂,Pi.smul_apply,smul_eq_mul]

theorem translation (u : Point 2) (h : P (fun _ => u)) : Realizes P u 0 0 := by
  refine ⟨fun _ => u,h,Killing.constant u,contDiff_const,rfl,?_,?_⟩
  · simp [jac]
  · have he : rate (fun _ => u) = fun _ => 0 := by funext x; simp [rate,jac]
    simp [he,along]

theorem dilation (h : P id) : Realizes P 0 1 0 := by
  refine ⟨id,h,Killing.dilation,contDiff_id,rfl,?_,?_⟩
  · simp [jac_id, Matrix.one_apply]
  · have he : rate id = fun _ => 1 := by funext x; simp [rate,jac_id]
    simp [he,along]

theorem rotation (a b : Fin 3) (h : P (rotateField a b)) :
    Realizes P 0 (-Motion.J a b) 0 := by
  refine ⟨rotateField a b,h,Killing.rotate a b,rotate_smooth a b,?_,jac_rotate a b 0,?_⟩
  · simp [rotateField]
  · have he : rate (rotateField a b) = fun _ => (-Motion.J a b) 0 0 :=
      funext fun x => jac_rotate a b x 0 0
    simp [he,along]

theorem special (j : Fin 3) (h : P (fun x => specialField x j)) :
    Realizes P 0 0 ((2:ℝ) • axis j) := by
  refine ⟨_,h,Killing.special j,special_smooth j,?_,?_,?_⟩
  · simp [specialField,radius]
  · simp [jac_special,specialFrame]
  · intro i
    have he : rate (fun x => specialField x j) = fun x => 2 * x j := by
      funext x
      rw [rate,jac_special,ite_eq_left rfl]
      simp only [specialFrame,Matrix.smul_apply,Matrix.sub_apply,
        Matrix.vecMulVec_apply,smul_eq_mul]
      ring
    rw [he, along_mul (contDiff_apply ℝ _ j), along_apply, Pi.smul_apply, smul_eq_mul]
    simp [axis,Pi.single_apply,delta]

end Realizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single.Killing
end
