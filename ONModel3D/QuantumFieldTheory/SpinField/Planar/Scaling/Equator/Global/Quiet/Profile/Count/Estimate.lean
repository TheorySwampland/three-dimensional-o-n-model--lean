module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Flux
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! One choice of constants for all annuli and both orders of
the marked sites. There is no regularity assumption on their weights. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate.Single
open Thermal.Exclusion.Wall.Prediction (pin)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Current.Lattice.Sector (box_real)
open Rigid.Special.WallFilter.Lattice (pair)

structure Estimate (ν : State) where
  α : ℝ
  C : ℝ
  B : ℝ
  c : ℕ
  test : Axis ν α C
  positive : 0 < B
  size : 16 ≤ c
  predict : ∀ R : ℕ, 1 ≤ R → ∀ i, prediction (spin i) R ≤ B * leg ν R
  direct : ∀ {r : ℕ} (w : Site → ℝ) {X : Observable}, 1 ≤ r →
    IsScalarProbe X → DependsOn X (box r : Set Site) →
    Local ν α (4096*r) (layer r w X) (B * charge r w X)
  exchange : ∀ {r R : ℕ} (w : Site → ℝ) {X : Observable},
    1 ≤ r → c*(4096*r) ≤ R → IsScalarProbe X → DependsOn X (box r : Set Site) →
    ∀ i, prediction (opposite r w X i - beta ν (layer r w X) • spin i) R ≤
      B * charge r w X * leg ν R * gain α (4096*r) R

variable {ν : State} {X : Observable}

theorem estimate (hν : IsFreeBoundaryState betaChi ν) : Nonempty (Estimate ν) := by
  obtain ⟨α,C,a⟩ := axis hν
  obtain ⟨U,hU,hu⟩ := a.layer_bound
  obtain ⟨V,hV,c,hc,hv⟩ := a.exchange
  obtain ⟨δ,D,g⟩ := growth_of_contact hν Current.bounded_twist (Current.Twist.contact_bounds hν)
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨W,hW,hw⟩ := center_upper g hH hp
  let B := max U (max V W)
  have h₁ : U ≤ B := le_max_left ..
  have h₂ : V ≤ B := le_max_of_le_right (le_max_left ..)
  have h₃ : W ≤ B := le_max_of_le_right (le_max_right ..)
  refine ⟨⟨α,C,B,c,a,hU.trans_le h₁,hc,fun R hr i => (spin_upper hw hr i).trans
    (mul_le_mul_of_nonneg_right h₃ (leg_pos hν R).le),?_,?_⟩⟩
  · intro r w X hr hx hs
    exact (hu w hr hx hs).mono (mul_le_mul_of_nonneg_right h₁ (charge_nonneg ..))
  intro r R w X hr hR hx hs i
  exact (hv w hr hR hx hs i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (charge_nonneg ..))
      (leg_pos hν _).le) (Real.rpow_nonneg (by positivity) _))

theorem pair_scalar (h : IsScalarProbe X) (m : ℕ) (f : Site → ℝ) :
    IsScalarProbe (pair m f X) := by
  obtain ⟨l,hl⟩ := h.supported
  refine IsScalarProbe.sum (fun z => f z • shift z X) (fun z => IsScalarProbe.smul ?_ (f z)) _
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  let r := max (l+1) n
  have hr : 1 ≤ r := by unfold r; omega
  have hz : z ∈ box (2048*r) := box_real.mpr
    (hn.le.trans (Nat.cast_le.mpr (by unfold r; omega)))
  exact scalar_shift hr hz (hl.mono (Finset.coe_subset.mpr
    (Critical.Cut.box_subset (by unfold r; omega)))) h

theorem flux_scalar {Y : Fin 3 → Observable} (h : IsScalarProbe X)
    (hy : ∀ i, IsScalarProbe (Y i)) (m : ℕ) (f : Site → ℝ) (v : Fin 3 → Site → ℝ) :
    IsScalarProbe (flux m f v Y X) := by
  rw [flux,← neg_one_smul ℝ]
  exact ((pair_scalar h _ _).smul _).sub
    (IsScalarProbe.sum _ (fun j => pair_scalar (hy j) _ _) _)

theorem opposite_bounded (hx : IsBoundedObservable X) (r : ℕ) (w : Site → ℝ) (i : Fin 2) :
    IsBoundedObservable (opposite r w X i) := by
  have hi : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  exact IsBoundedObservable.finsetSum (fun z => w z • (X * shift (-z) (spin i)))
    (fun z => (hx.mul (hi.translate (-z))).smul (w z)) (annulus r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
