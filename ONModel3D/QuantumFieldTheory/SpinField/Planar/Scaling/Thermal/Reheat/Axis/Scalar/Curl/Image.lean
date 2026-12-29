module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Germ

/-! On every separated configuration the physical divergence
is the reading of the contracted first descendant. The radius
used to define the descendant is independent of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

open Stress.Geometry
open Stress.Multiple.Expansion (outerState)
open NonGaussian.Harmonic.Pair (axisPoint)

def column (F : Entries) (j : Fin 3) : ScalarEntries :=
  fun n l y x => contraction (F n l y) x j

structure Image (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (F : Entries) where
  tensor : Fin 3 → Fin 3 → Space G Δ
  trace : ∑ i, tensor i i = 0
  degree : ∀ i j, Eigen G Δ 3 (tensor i j)
  reads : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n)
    (x : Point 2), Function.Injective (Fin.cons x y) → ∀ i j,
      F n l y i j x = ((Real.sqrt 2)^n)⁻¹ * Mirror.evaluate G Δ l x y (tensor i j)

variable {F : Entries} {n : ℕ} {y : Config 2 n} {x : Point 2} {s : ℝ}
    (d : Image G Δ F)

def Image.source (hr : Regular r) (j : Fin 3) : Space G Δ :=
  ∑ i, raised G Δ hr.radius i (d.tensor i j)

theorem Image.power (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (j : Fin 3) : Eigen G Δ 4 (d.source hr j) :=
  sum_raised hc hb hr d.degree j

theorem Image.measure (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y))
    (hs : 0 < s) (ho : ∀ k, 1 < radius (magnify s (x,y) k)) (j : Fin 3) :
    s^((n:ℝ)*Δ+3) * s * ⟪d.source hr j,outerState G Δ l (magnify s (x,y))⟫_ℝ =
      (Real.sqrt 2)^n * (r^(3:ℝ) * column F j n l y x) := by
  have hh := magnify_injective (p := (x,y)) hs (Fin.cons_injective_iff.mp hi).2
  let a := external l hh ho
  have hp (i) : ⟪raised G Δ hr.radius i (d.tensor i j),vector G Δ a⟫_ℝ =
      r^(3:ℝ) * ⟪d.tensor i j,K G Δ l (inversion ∘ magnify s (x,y)) i⟫_ℝ := by
    rw [← lift_raw,raised_adjoint hc hb (transverse_bound hc hb) hr,d.degree i j _ hr.radius,
      real_inner_smul_left,K₀,lin_raw]
    rfl
  have hd (i) : fderiv ℝ (F n l y i j) x (Rotation.axis i) =
      ((Real.sqrt 2)^n)⁻¹ * (s^((n:ℝ)*Δ+3) * (a.scale Δ *
        (s * ⟪d.tensor i j,K G Δ l (inversion ∘ magnify s (x,y)) i⟫_ℝ))) := by
    rw [Scalar.differential hc hb (d.degree i j) l hi _
      (fun z hz => d.reads l y z hz i j)]
    exact congrArg (fun z : ℝ => ((Real.sqrt 2)^n)⁻¹ * z)
      (Mirror.evaluate_derivative hc hb (d.degree i j) l hi hs ho i)
  rw [Stress.Multiple.Expansion.outerState_eq G Δ l hh ho,real_inner_smul_right]
  change s^((n:ℝ)*Δ+3) * s * (a.scale Δ *
    ⟪∑ i, raised G Δ hr.radius i (d.tensor i j),vector G Δ a⟫_ℝ) =
      _ * (_ * ∑ i, fderiv ℝ (F n l y i j) x (Rotation.axis i))
  rw [sum_inner]
  simp only [hp,hd,← Finset.mul_sum]
  have hn : (Real.sqrt 2)^n ≠ 0 := by positivity
  field_simp

theorem Image.exterior (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y))
    (ho : ∀ k, 1 < radius (y k - x)) (j : Fin 3) :
    ⟪d.source hr j,outerState G Δ l (fun k => y k - x)⟫_ℝ =
      (Real.sqrt 2)^n * (r^(3:ℝ) * column F j n l y x) := by
  have hm : magnify 1 (x,y) = fun k => y k - x := by funext k; simp [magnify]
  have he := d.measure hc hb hr l hi one_pos (by rw [hm]; exact ho) j
  rwa [Real.one_rpow,one_mul,one_mul,hm] at he

theorem Image.tests (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (j : Fin 3) :
    Sphere.Reads (fun n l y x => r^(3:ℝ) * column F j n l y x) (d.source hr j) := by
  intro a
  have hi : Function.Injective (Fin.cons 0 a.outer) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => exterior_ne a.outside i hi,a.outer_distinct⟩
  have he := d.exterior hc hb hr a.label hi (by simpa using a.outside) j
  have hinv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hword : outerState G Δ a.label a.outer = a.scale Δ • vector G Δ a := by
    change size Δ (inversion ∘ a.outer) • state G Δ a.label (inversion ∘ a.outer) = _
    rw [hinv,vector_eq_state]
    rfl
  simp only [sub_zero,hword,real_inner_smul_right] at he
  exact (eq_div_iff (a.scale_pos Δ).ne').mpr ((mul_comm _ _).trans he)

theorem Image.vanishes (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (hz : d.source hr 0 = 0) (t : ℝ) (ht : 0 < t) (p : Probe) :
    divergence F t p = 0 := by
  have hi := p.separated ht
  obtain ⟨s,hs,ho⟩ := Mirror.has_scale hi
  have he := d.measure hc hb hr p.label hi hs ho 0
  rw [hz,inner_zero_left,mul_zero] at he
  have h₀ := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  have hz' := (mul_eq_zero.mp h₀).resolve_left (Real.rpow_pos_of_pos hr.radius.1 _).ne'
  change ((-column F 0 p.n p.label p.position (axisPoint (-t)) : ℝ) : ℂ) = 0
  rw [hz',neg_zero,Complex.ofReal_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
