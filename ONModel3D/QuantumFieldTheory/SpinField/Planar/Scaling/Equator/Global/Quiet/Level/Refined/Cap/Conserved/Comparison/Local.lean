module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Comparison.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
import Mathlib.Tactic.Ring

/-! Read the actual cluster stress against the two magnetic packets.
Only the local angular Ward action and the common ring are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction (Kernel)
open Stress (magneticExtension wardPartial wardPartial_apply)
open Stress.Insertion.Radial (Space Eigen Band Lowest BoundedOrbit flow)
open Stress.Multiple.Expansion.Window
open Stress.Visible.Spin (Family)
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {K : Kernel 2} {μ : FieldLaw 2} {Δ p d : ℝ}
    {A : Table ι} {B : Table κ} {C : Table τ} {r : Spacing}
    {x y : Point 2}
local notation "G₀" => magneticExtension K
variable {u v : Space (magneticExtension K) Δ}

open Stress.Insertion.Radial (Primary angularVelocity magnify)
open Stress.Insertion.Radial.Mirror (values active_entry evaluate_eq)
open Stress.WardFlux.Single (LocalLaw localCharge current)
open Stress.Collision (turn turn_skew)
open Stress.Multiple.Expansion.Window.Table (ringRegion sources finite)
open StressTensor.IsingIII.WardCharge (action)
variable {i j : Fin 3} {g : RealTest}
    {U : Family (Primary (magneticExtension K) Δ 3)}
local notation "physicalKernel" => Stress.Insertion.Radial.Mirror.active G₀ Δ (values U)

theorem rotate (hl : MagneticLaw μ K Δ) (hU : LocalLaw physicalKernel K Δ)
    {a : Block} (ha : a.OnRing) {Y : Config 2 a.n} (hy : Y ∈ a.region)
    (hg : HasCompactSupport ⇑g) (hs : ∀ k, tsupport ⇑(wardPartial ℝ k g) ⊆ ringRegion)
    (i j : Fin 3) :
    (∫ x, ∑ k : Fin 3 × Fin 3, torqueTest (turn i j) g k x *
      Stress.Multiple.Expansion.measure G₀ Δ a.l 32 x Y (U k.1 k.2).val) =
      action Δ (angularField i j g) (K a.n a.l) Y := by
  have hu : ContDiff ℝ ∞ (turn i j).mulVec :=
    (turn i j).mulVecLin.toContinuousLinearMap.contDiff
  have hz (k : Fin a.n) : ∀ᶠ z in 𝓝 (Y k), g z = g (Y k) :=
    ring_stationary g hs (ha.off hy k)
  have he := hU a.l (g := ⇑g) (c := fun k => g (Y k)) (ha.distinct Y hy)
    hu (killing_mulVec (turn_skew i j)) (g.smooth _) hg hz
  rw [← rotation_action Δ _ i j hz,← he]
  unfold localCharge
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Fintype.sum_prod_type,current,Finset.sum_mul,torqueTest,active_entry,values]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have he' : fderiv ℝ g x (axis k) = wardPartial ℝ k g x := (wardPartial_apply k g x).symm
  rw [he']
  by_cases hz' : wardPartial ℝ k g x = 0
  · rw [hz',mul_zero,zero_mul,mul_zero]
  have hx := hs k (subset_tsupport _ (Function.mem_support.mpr hz'))
  have hf := ha.far Y hy x hx
  have hi : Function.Injective (Fin.cons x Y) := by
    refine Fin.cons_injective_iff.mpr ⟨?_,ha.distinct Y hy⟩
    rintro ⟨b,rfl⟩
    have hh := hf b
    norm_num [magnify,radius] at hh
  rw [evaluate_eq hl.conformal hl.orbit (U k l).property.1 a.l hi
    (by norm_num : (0:ℝ) < 32) hf]
  ring

theorem variation (hl : MagneticLaw μ K Δ) (ha : A.valid) (hb : B.valid)
    (hr : r.val ≤ 1/32) (hne : ∀ x, radius x < 1/8 → g x = 1)
    (hfa : ∀ x, 1/4 < radius x → g x = 0) (i j : Fin 3) :
    (∑ k, (sources Δ r A B).coeff k * ∫ y, ((sources Δ r A B).term k).weight y *
      action Δ (angularField i j g)
        (K ((sources Δ r A B).term k).n ((sources Δ r A B).term k).l) y) =
    ∫ φ, ((A.approx Δ r 0).angle i j).value φ *
      ((B.approx Δ r 0).invert Δ).value φ ∂μ.toMeasure := by
  have hK : Stress.WardFlux.MagneticSmooth K := by
    intro n l y hy
    rw [← Stress.magneticExtension_spin K n l]
    exact (hl.conformal.smooth _ _).contDiffAt
      ((Stress.Fixed.Construction.isOpen_injective_config n).mem_nhds hy)
  rw [← Table.angle_moment hl.moments]
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·)
    (Block.action_join (Table.sources_region ha hb Δ hr k) hl.represents hK Δ i j g ?_ ?_)
  · intro t z hz
    have ht := ((ha.punctured Δ r 0 k.1).subset t hz).2
    rw [sub_zero] at ht
    exact ((Stress.Geometry.continuous_radius.tendsto z).eventually_lt_const
      (by linarith only [ht,hr] : radius z < 1/8)).mono hne
  intro t z hz
  have ht : 1 < radius z := (hb.infinity Δ (small_le hr) k.2).subset t hz
  exact ((Stress.Geometry.continuous_radius.tendsto z).eventually_const_lt
    (by linarith only [ht] : 1/4 < radius z)).mono hfa

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Comparison
end
