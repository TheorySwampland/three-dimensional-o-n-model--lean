module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Pole.Vector
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Rotation

/-! Test a scalar plane limit against every ordered color tuple. The
common gain for the normalized field is kept in each factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Critical Critical.Interaction
open NonGaussian.Threshold (free_at_chi)
open Uniqueness.Rank.Radial.Spin (Frame Color)
open Stress.Fixed (IsScalarProbe)
open Stiffness.Markov (given reindex integral_mul_condExp stronglyMeasurable_of_dependsOn integrable_mul)
open CenterPlane (observed observed_le condExp_eq_of_tests)
open Positive.Transfer (plane)
open Positive.Cross (Space backward)
open Mixing (borel borel_ae)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving)


open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (lattice insert pull lattice_limit)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Rigid.Special.Axis.Purity (carry carry_ae)
open Planar.Recovery.Separation.Transfer (Square)
open Planar.Recovery.Strong.Exterior (Cylinder)
open QFTInfra.Foundation

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Lattice} {X : Ξ → Field 2}
    {ν : ProbabilityMeasure Lattice} {Q : FieldLaw 2}
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    (hν : IsFreeBoundaryState betaChi ν)

open Stress.Fixed.Construction.WallGate.Thin.Law
  (trim continuous_trim trim_le trim_le_abs trim_eventually)
open Equator.Rigid.Special.Axis.MagneticNet (spin_product_memLp_eight)
open Planar.Recovery.Strong.Magnetic (Window)
open FirstZero (RegularLaw)
open scoped BoundedContinuousFunction

variable {F : ℕ → Lattice → Field 2} {G H : Field 2 → ℝ}
    {Y : ℕ → Lp ℝ 2 ν.toMeasure} {x : Lp ℝ 2 Q.toMeasure} {m : ℕ}

open Uniqueness.Rank.Radial.Spin (Invariant coefficient push product_push)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Uniqueness.Rank.Radial.Wall.Read.Symmetry (rotated)
open Stress.Geometry.Probe (component_compact)
open Sample.Pole (row probe probe_ae row_apply)
open Planar.Recovery.Plane (space project)

variable {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (r : Realization ρ ν.toMeasure Q π X (fun i => Planar.Recovery.Strong.Mesh.field S z (a i)))
    (hS : IsRawField S) (hQ : RegularLaw Q)

private theorem compact_push (V : Frame) {t : SpinTest 2} (ht : HasCompactSupport ⇑t) :
    HasCompactSupport ⇑(push V t) :=
  ht.comp_left (g := fun x => V x) (map_zero _)

include hu hν hS r hQ in
theorem Follows.spin (h : Follows ν Q U π X ρ Y x) (hs : ∀ i, Scalar ν (Y i))
    {f : Fin m → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    Invariant (fun l : Color m => ∫ ω, x ω * (row Q l f).apply ω ∂Q.toMeasure) := by
  intro B l
  let t (k : Color m) (i : Fin m) := componentTest (N := 2) (k i) (f i)
  let V (ω : Field 2) := ∏ i, gain Q * ω (push B (t l i))
  have ht (k : Color m) : Tested Q (row Q k f).apply :=
    tested hQ (gain Q) (a := t k) (fun i => component_compact _ (hf i))
  have hv : Tested Q V := tested hQ (gain Q) (a := fun i => push B (t l i))
    (fun i => compact_push B (component_compact _ (hf i)))
  have he : (∫ ω, x ω * (row Q l f).apply ω ∂Q.toMeasure) =
      ∫ ω, x ω * V ω ∂Q.toMeasure := by
    refine Follows.invariant hu hν r h hs B.symm (ht l) hv ?_
    intro i σ
    change (row Q l f).apply ((z (a i)).val • S (a i) (rotate B.symm σ)) = _
    rw [rotated hS B z]
    rfl
  have hx (ω : Field 2) :
      x ω * V ω = ∑ j, coefficient B l j * (x ω * (row Q j f).apply ω) := by
    have hp := product_push B ω l f
    simp only [V,row_apply,Finset.prod_mul_distrib]
    change x ω * ((∏ _i : Fin m, gain Q) *
      Uniqueness.Rank.Radial.Spin.product (ω.comp (push B)) l f) = _
    rw [hp,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      unfold Uniqueness.Rank.Radial.Spin.product
      ac_rfl
  dsimp only
  rw [he]
  simp_rw [hx]
  have hi (j : Color m) : Integrable (fun ω => x ω * (row Q j f).apply ω) Q.toMeasure :=
    (Lp.memLp x).integrable_mul (ht j).square
  rw [integral_finsetSum _ fun j _ => (hi j).const_mul (coefficient B l j)]
  simp only [integral_const_mul]

theorem observed_inner (v : space Q) (l : Color m) (f : Fin m → RealTest) :
    (⟪v,project Q (probe hQ l f)⟫_ℂ).re =
      ∫ ω, re Q.toMeasure v.val ω * (row Q l f).apply ω ∂Q.toMeasure := by
  rw [Planar.Recovery.Plane.project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,L2.inner_def]
  refine Eq.trans (Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) v.val (probe hQ l f))).symm (integral_congr_ae ?_)
  filter_upwards [Complex.reCLM.coeFn_compLpL v.val,probe_ae hQ l f] with ω hx hy
  simp only [Complex.reCLM_apply]
  rw [RCLike.inner_apply,hy,show re Q.toMeasure v.val ω = (v.val ω).re from hx,
    Complex.mul_re,Complex.conj_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,mul_comm]

theorem vacuum_inner (v : space Q) :
    (⟪v,Planar.Recovery.Plane.vacuum Q⟫_ℂ).re =
      ∫ ω, re Q.toMeasure v.val ω ∂Q.toMeasure := by
  change (⟪v.val,(Planar.Recovery.Plane.vacuum Q).val⟫_ℂ).re = _
  rw [L2.inner_def]
  refine Eq.trans (Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) v.val (Planar.Recovery.Plane.vacuum Q).val)).symm
    (integral_congr_ae ?_)
  filter_upwards [Complex.reCLM.coeFn_compLpL v.val,
    Planar.Recovery.Plane.vacuum_ae Q] with ω hx hy
  simp only [Complex.reCLM_apply]
  rw [RCLike.inner_apply,hy,one_mul,Complex.conj_re]
  exact hx.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Observed
end
