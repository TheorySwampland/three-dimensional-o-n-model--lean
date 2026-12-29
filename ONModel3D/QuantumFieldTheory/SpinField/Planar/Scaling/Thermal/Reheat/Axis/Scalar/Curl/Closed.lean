module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Invariant
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Germ

/-! Transfer the Euclidean curl identity to a radial vector
by differentiating the shifted exterior word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

open Filter Stress.Geometry
open Stress.Insertion.Radial.Mirror (Balanced Internal)
open Stress.Multiple.Expansion (outerState)
open scoped Topology ContDiff

def Closed (F : Entries) : Prop :=
  ∀ (a : Word) (i j : Fin 3),
    fderiv ℝ (column F j a.length a.label a.outer) 0 (axis i) =
      fderiv ℝ (column F i a.length a.label a.outer) 0 (axis j)

variable {F : Entries} {n : ℕ} {y : Config 2 n} {x : Point 2}
    (d : Image G Δ F) (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include d hc hb

theorem Image.smooth (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y))
    (i j : Fin 3) : ContDiffAt ℝ ∞ (F n l y i j) x := by
  have he : F n l y i j =ᶠ[𝓝 x] fun z =>
      ((Real.sqrt 2)^n)⁻¹ * Mirror.evaluate G Δ l z y (d.tensor i j) :=
    (Scalar.nearby hi).mono fun z hz => d.reads l y z hz i j
  exact (contDiffAt_const.mul
    ((Mirror.evaluate_smooth hc hb (d.degree i j) l (p := (x,y)) hi).comp
      (f := fun z => (z,y)) x (contDiffAt_id.prodMk contDiffAt_const))).congr_of_eventuallyEq he

theorem Image.column_smooth (l : Fin n → Fin 2) (hi : Function.Injective (Fin.cons x y))
    (j : Fin 3) : ContDiffAt ℝ ∞ (column F j n l y) x := by
  change ContDiffAt ℝ ∞ (fun z => ∑ i, fderiv ℝ (F n l y i j) z (Rotation.axis i)) x
  exact ContDiffAt.sum fun i _ =>
    ((d.smooth hc hb l hi i j).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := Rotation.axis i))

theorem Image.shift (hr : Regular r) (a : Word) (i j : Fin 3) :
    a.scale Δ * ⟪d.source hr j,K G Δ a.label a.point i⟫_ℝ =
      (Real.sqrt 2)^a.length * (r^(3:ℝ) *
        fderiv ℝ (column F j a.length a.label a.outer) 0 (axis i)) := by
  have hi : Function.Injective (Fin.cons 0 a.outer) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => exterior_ne a.outside i hi,a.outer_distinct⟩
  have ho : ∀ k, 1 < radius (magnify 1 ((0 : Point 2),a.outer) k) := by
    simpa [magnify] using a.outside
  have hm := through ((d.column_smooth hc hb a.label hi j).differentiableAt (by simp)) (axis i)
  refine (outer_shift_deriv hc (d.source hr j) a i).unique
    (((hm.const_mul (r^(3:ℝ))).const_mul _).congr_of_eventuallyEq ?_)
  filter_upwards [Stress.WardFlux.Single.eventual_chart hi ho i] with s hs
  simpa only [zero_add] using
    d.exterior hc hb hr a.label hs.1 (by simpa [magnify] using hs.2) j

theorem Image.closed (hr : Regular r) (h : Closed F) (i j : Fin 3) :
    raised G Δ hr.radius i (d.source hr j) = raised G Δ hr.radius j (d.source hr i) := by
  apply inner_vector_ext
  intro a
  have he := (d.shift hc hb hr a i j).trans ((congrArg
    (fun z : ℝ => (Real.sqrt 2)^a.length * (r^(3:ℝ) * z)) (h a i j)).trans
      (d.shift hc hb hr a j i).symm)
  have hs := mul_left_cancel₀ (a.scale_pos Δ).ne' he
  have hp (i j : Fin 3) :
      ⟪raised G Δ hr.radius i (d.source hr j),vector G Δ a⟫_ℝ =
        r^(4:ℝ) * ⟪d.source hr j,K G Δ a.label a.point i⟫_ℝ := by
    rw [← lift_raw,raised_adjoint hc hb (transverse_bound hc hb) hr,
      d.power hc hb hr j _ hr.radius,real_inner_smul_left,K₀,lin_raw,Word.K]
  rw [hp,hp,hs]

theorem Image.conserved
    (hgap : ∀ v : Space G Δ, Eigen G Δ 1 v → Internal v → v = 0)
    (h : Closed F)
    (hi : ∀ (a : Word), ¬Balanced a.label → ∀ i, column F i a.length a.label a.outer 0 = 0)
    (hs : ∀ (a : Word) (B : Stress.Tensor), B.transpose * B = 1 → ∀ i,
      column F i a.length a.label (B.mulVec ∘ a.outer) 0 =
        ∑ j, B i j * column F j a.length a.label a.outer 0) :
    ∀ t > (0:ℝ), ∀ p : Probe, divergence F t p = 0 := by
  obtain ⟨r,hr⟩ := exists_regular
  have hr' := d.tests hc hb hr
  have hq : ∀ i, Internal (d.source hr i) :=
    fun i => (hr' i).internal fun a ha => by rw [hi a ha,mul_zero]
  have hv : Covariant (d.source hr) :=
    vector_covariant_scaled hc (r^(3:ℝ)) (f := column F) hr' hs
  have hz := stress_zero hc hb hgap hr (d.power hc hb hr) hq hv d.trace
    (fun _ => rfl) (d.closed hc hb hr h)
  exact d.vanishes hc hb hr (hz 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
