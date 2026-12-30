module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The marked special flux is a centered polar reading at scale
128 times the inner radius. Its wall constant is independent of
the inner radius and of the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Thermal.Exclusion.Wall.Prediction (pin)
open Equator.Quiet.Profile.Insertion (edge)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {F : Frame} {U : Raw} {u P M : ℝ} {Z : Observable}

theorem marked_support (hu : 0 < u) (hR : 128 ≤ u * exp F.t)
    (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hs : DependsOn Z (box (Count.inner (exp F.t) u) : Set Site)) (k : Fin 3) :
    DependsOn (marked F U u Z k) (box (4096 * Count.inner (exp F.t) u) : Set Site) := by
  intro σ τ he
  have he' := dependsOn_box_mono
    (by omega : Count.inner (exp F.t) u ≤ 4096 * Count.inner (exp F.t) u) hs he
  rw [marked_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, he', row, F.surface_pair hu hR]
  rw [layer_support (Count.inner_bounds hR).1 (E.support i j) _ he]

theorem marked_reading (hν : IsFreeBoundaryState betaChi F.ν)
    (hu : 0 < u) (hR : 128 ≤ u * exp F.t)
    (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hb : IsBoundedObservable Z) (hs : DependsOn Z (box (Count.inner (exp F.t) u) : Set Site))
    (hp : Polar (marked F U u Z)) (k : Fin 3) :
    Reading F.ν (128 * u * exp F.t / 2) (marked F U u Z k) := by
  have h₁ : IsBoundedObservable (marked F U u Z k) := (field_scalar E k).bounded.mul hb
  refine ⟨h₁, dependsOn_box_mono (Nat.le_floor ?_) (marked_support hu hR E hs k), ?_⟩
  · push_cast
    linarith only [(Count.inner_bounds hR).2.1]
  have he : signedPermutation (Equiv.refl _) (Stress.direction ∘ fun _ => false) = Neg.neg := by
    funext x i
    simp [signedPermutation, Stress.direction]
  have hi := integral_signedPermutation (Threshold.reflected hν).1.cubic
    (Equiv.refl _) (fun _ => false) h₁.1
  simp only [he, hp.odd, integral_neg] at hi
  exact neg_eq_self.mp hi

theorem estimate : ∃ K > (0 : ℝ), ∀ {F : Frame} {U : Raw} {u P M : ℝ} {Z : Observable},
    IsFreeBoundaryState betaChi F.ν → 0 < u → 128 ≤ u * exp F.t →
    CubicTensor U → Scalar F.A →
    Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A) →
    Scalar Z → IsBoundedObservable Z → DependsOn Z (box (Count.inner (exp F.t) u) : Set Site) →
    u^3 * prediction Z (Count.inner (exp F.t) u) ≤ M →
    Polar (marked F U u Z) ∧
    (∀ k, Reading F.ν (128 * u * exp F.t / 2) (marked F U u Z k)) ∧
    WallFilter.m (128 * u * exp F.t) (marked F U u Z) ≤ K * P * M / u^2 := by
  obtain ⟨C, hC, hc⟩ := pin Current.bounded_twist
  obtain ⟨H, hH, he⟩ := edge
  refine ⟨27 * factor C H, mul_pos (by norm_num) (factor_pos hC hH), ?_⟩
  intro F U u P M Z hν hu hR hU hA E hZ hb hs hp
  have ha := marked_polar hU hA E hZ
  refine ⟨ha, marked_reading hν hu hR E hb hs ha, ?_⟩
  have hr : 4096 * Count.inner (exp F.t) u ≤ ⌊128 * u * exp F.t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [(Count.inner_bounds hR).2.1, hR]
  refine (Finset.sum_le_sum (s := Finset.univ)
    fun k _ => marked_price hC hc hH he hu hR hr E hb hs hp k).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
