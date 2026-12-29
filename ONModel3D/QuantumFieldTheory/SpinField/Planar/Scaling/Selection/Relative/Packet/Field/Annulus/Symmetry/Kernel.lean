module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! Shrink compact probes after applying the internal signed
permutation. Its sign is a product over the source labels of the
word, with no sum over other representations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry

open Critical MeasureTheory Filter Stress
open QFTInfra.Foundation (Point Config)
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {Q : FieldLaw 2} {Δ : ℝ}

open FirstZero.Ball (integrate integrate_limit RealWord)
open Uniqueness.Rank.Radial.Spin (product push product_invariant)

abbrev Internal := Signed (Fin 2)

def factor {n : ℕ} (g : Internal) (l : Fin n → Fin 2) := ∏ i, g.sign (l i)

theorem component (g : Internal) (j : Fin 2) (f : RealTest) :
    push (Recovery.Letter.Restart.Symmetry.spin g) (componentTest (N := 2) j f) =
      g.sign j • componentTest (N := 2) (g.perm j) f :=
  SchwartzMap.ext fun x => spin_component g j f x

variable {n : ℕ} (s : Radial.System Q Δ) (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))

include ho in
theorem word_sign (g : Internal) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    RealWord (normalizedLaw Q) l f =
      factor g l * RealWord (normalizedLaw Q) (g.perm ∘ l) f := by
  have he (ω : Field 2) :
      product (ω.comp (push (Recovery.Letter.Restart.Symmetry.spin g))) l f =
        factor g l * product ω (g.perm ∘ l) f := by
    unfold product factor
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (congrArg ω (component g (l i) (f i))).trans (map_smul ω _ _)
  rw [product_invariant (Recovery.Letter.Restart.Symmetry.spin g) ho]
  simp_rw [he]
  rw [integral_const_mul]
  rfl

include s in
theorem point_limit (l : Fin n → Fin 2) {x : Config 2 n} (hx : Function.Injective x) :
    Tendsto (fun k => RealWord (normalizedLaw Q) l (Rotation.probes x k)) atTop
      (𝓝 (normalizedKernel Q n l x)) := by
  refine (integrate_limit (G := normalizedKernel Q n l)
    (fun y hy => (s.geometry.continuous _ _ y hy).continuousWithinAt)
    hx Rotation.radius_tendsto (Rotation.probes_bump x)).congr fun k => ?_
  exact (s.moments n l (Rotation.probes x k)
    (fun i => (Rotation.probes_bump x k i).hasCompactSupport)).2.symm

include s ho in
theorem kernel_sign (g : Internal) (l : Fin n → Fin 2) {x : Config 2 n}
    (hx : Function.Injective x) :
    normalizedKernel Q n l x = factor g l * normalizedKernel Q n (g.perm ∘ l) x := by
  refine tendsto_nhds_unique (point_limit s l hx)
    (((point_limit s (g.perm ∘ l) hx).const_mul (factor g l)).congr fun k => ?_)
  exact (word_sign ho g l _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry
end
