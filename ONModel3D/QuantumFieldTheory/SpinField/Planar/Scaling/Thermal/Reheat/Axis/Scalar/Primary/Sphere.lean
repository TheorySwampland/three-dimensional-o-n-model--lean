module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Riesz

/-! A finite bound on unit-sphere exterior tests determines a
unique radial vector. All magnetic scale factors are restored
before comparing it with the physical mixed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_eq)
open scoped InnerProductSpace

def test (Δ : ℝ) (A : ScalarEntries) (a : Word) : ℝ :=
  (Real.sqrt 2)^a.length * A a.length a.label a.outer 0 / a.scale Δ

def Bound (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (A : ScalarEntries) : Prop :=
  ∃ C ≥ (0:ℝ), ∀ p : Raw, ‖lin (test Δ A) p‖ ≤ C * ‖lift G Δ p‖

def Reads {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} (A : ScalarEntries) (v : Space G Δ) : Prop :=
  ∀ a : Word, ⟪v,vector G Δ a⟫_ℝ = test Δ A a

def Scaled (Δ : ℝ) (A : ScalarEntries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ r > (0:ℝ),
      A n l y x = r ^ ((n:ℝ)*Δ + 3) * A n l (magnify r (x,y)) 0

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {A : ScalarEntries} {v : Space G Δ}

theorem Bound.vector (h : Bound G Δ A) : ∃ v : Space G Δ, Reads A v := by
  obtain ⟨_,hc,hb⟩ := h
  obtain ⟨v,_,hv⟩ := riesz_word hc hb
  exact ⟨v,hv⟩

theorem Reads.unique (h : Reads A v) {w : Space G Δ} (hw : Reads A w) : v = w :=
  inner_vector_ext fun a => (h a).trans (hw a).symm

theorem Reads.exterior (h : Reads A v) {n : ℕ} (l : Fin n → Fin 2)
    {y : Config 2 n} (hi : Function.Injective y) (hy : ∀ i, 1 < radius (y i)) :
    ⟪v,outerState G Δ l y⟫_ℝ = (Real.sqrt 2)^n * A n l y 0 := by
  rw [outerState_eq G Δ l hi hy,real_inner_smul_right,h,test,external_outer]
  exact mul_div_cancel₀ _ ((external l hi hy).scale_pos Δ).ne'

theorem Reads.value (h : Reads A v) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hv : Eigen G Δ 3 v) (ha : Scaled Δ A)
    {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2)
    (hi : Function.Injective (Fin.cons x y)) :
    A n l y x = ((Real.sqrt 2)^n)⁻¹ * Mirror.evaluate G Δ l x y v := by
  obtain ⟨r,hr,hd⟩ := Mirror.has_scale hi
  have hh := magnify_injective (p := (x,y)) hr (Fin.cons_injective_iff.mp hi).2
  rw [ha l y x hi r hr,Mirror.evaluate_eq hc hb hv l hi hr hd,
    Stress.Multiple.Expansion.measure,innerSL_apply_apply,real_inner_smul_left,real_inner_comm,
    h.exterior l hh hd,mul_left_comm ((Real.sqrt 2)^n)⁻¹,inv_mul_cancel_left₀ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
