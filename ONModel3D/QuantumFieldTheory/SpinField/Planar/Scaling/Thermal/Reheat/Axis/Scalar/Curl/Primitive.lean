module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Degree

/-! A curl-free divergence at a conformal endpoint vanishes
identically. The zero scalar then supplies the normalized
primitive on every separated configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

open Stress.Insertion.Radial.Mirror (Internal)

variable {F : Entries} {n : ℕ} {y : Config 2 n} {x : Point 2}

theorem TensorLaw.image (h : TensorLaw F) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ)
    (ha : ∀ i j, Sphere.Scaled Δ (fun k l y => F k l y i j))
    (hr : ∀ i j, ∃ v : Space G Δ, Sphere.Reads (fun k l y => F k l y i j) v) :
    Nonempty (Image G Δ F) := by
  choose T ht using hr
  have hd (i j) := (ht i j).degree hc hb (ha i j)
  have he (a : Word) : Function.Injective (Fin.cons 0 a.outer) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => exterior_ne a.outside i hi,a.outer_distinct⟩
  exact ⟨⟨T,Sphere.Reads.trace (fun i => ht i i) (fun a => h.trace a.label _ _ (he a)),hd,
    fun l y x hi i j => (ht i j).value hc hb (hd i j) (ha i j) l y x hi⟩⟩

variable (d : Image G Δ F) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hgap : ∀ v : Space G Δ, Eigen G Δ 1 v → Internal v → v = 0)
    (h : TensorLaw F) (hcurl : Closed F)

include d hc hb hgap h hcurl

theorem Image.zero (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y)) (j : Fin 3) :
    contraction (F n l y) x j = 0 := by
  obtain ⟨r,hr⟩ := exists_regular
  have hq : ∀ i, Internal (d.source hr i) := by
    intro i
    apply (d.tests hc hb hr i).internal
    intro a ha
    change r^(3:ℝ) * contraction (F a.length a.label a.outer) 0 i = 0
    rw [h.contraction_unbalanced a ha,Pi.zero_apply,mul_zero]
  have hv : Covariant (d.source hr) :=
    vector_covariant_scaled hc (r^(3:ℝ)) (f := column F) (d.tests hc hb hr)
      (h.contraction_word fun l _ _ hi i j => (d.smooth hc hb l hi i j).differentiableAt (by simp))
  have hz := stress_zero hc hb hgap hr (d.power hc hb hr) hq hv d.trace
    (fun _ => rfl) (d.closed hc hb hr hcurl)
  obtain ⟨s,hs,ho⟩ := Mirror.has_scale hi
  have he := d.measure hc hb hr l hi hs ho j
  rw [hz j,inner_zero_left,mul_zero] at he
  have h₀ := (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  exact (mul_eq_zero.mp h₀).resolve_left (Real.rpow_pos_of_pos hr.radius.1 _).ne'

theorem Image.primitive : Nonempty (Primitive G Δ F) := by
  refine ⟨{
    tensor := d.tensor
    scalar := 0
    value := fun _ _ _ _ => 0
    trace := d.trace
    degree := d.degree
    dimension := fun _ _ => by rw [map_zero,smul_zero]
    fixed := fun _ _ => map_zero _
    internal := fun _ _ => inner_zero_left _
    entries := d.reads
    readings := fun _ _ _ _ => by rw [map_zero,mul_zero]
    derivative := fun l y x hi j => ?_
  }⟩
  have he := d.zero hc hb hgap h hcurl l hi j
  change fderiv ℝ (fun _ : Point 2 => (0:ℝ)) x (Rotation.axis j) =
    contraction (F _ l y) x j
  rw [he]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
