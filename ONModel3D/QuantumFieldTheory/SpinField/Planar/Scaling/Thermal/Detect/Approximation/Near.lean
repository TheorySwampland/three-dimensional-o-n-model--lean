module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Expansion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite list of observables in a shell predicts every bounded test in the
inner cube. If each of them is close to a polynomial of fixed complexity,
the test is close to such a polynomial after the update of a larger cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical NonGaussian MeasureTheory StatisticalMechanics
open Detect.Displacement.Report (wall)
open Displacement.Odd (sixth bounded_pow)
open Displacement.Report (Expansion.bounded Expansion.mono)
open Fold (polynomial)
open Detect.Gap.Report (integral_free_update)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable}
    {K N n l r : ℕ} {δ d : ℝ}

theorem wall_sixth (hr : 0 < r) (hX : IsBoundedObservable X) :
    Detect.Displacement.Odd.moment β r (wall β r X) ≤ Detect.Displacement.Odd.moment β r X := by
  have h₁ : IsBoundedObservable fun _ : SpinConfiguration 2 => (1:ℝ) :=
    .of_continuous continuous_const
  have hu := integral_free_update (β := β)
    (freeCube_interior (n := 2*r) (by omega : 0 < 2*r) (by omega : r-1 ≤ 2*r))
    (bounded_pow hX 6) h₁ fun _ _ _ => rfl
  simp only [mul_one] at hu
  refine (integral_mono ((bounded_pow ((bounded_update hX) _) 6).integrable _)
    ((bounded_update (bounded_pow hX 6) _).integrable _) fun σ => ?_).trans_eq hu.symm
  have h := Detect.Displacement.Posterior.power_gibbs (β := β) (by decide : 2 ≤ 2*6) hX
    (box (r-1)) σ
  have he : Displacement.Posterior.power (2*6) X = fun σ => |X σ|^6 :=
    funext fun σ => Displacement.Posterior.power_twice ..
  rwa [he,Displacement.Posterior.power_twice] at h

/-- Every bounded test on the cube of radius r is close to a polynomial. -/
def Near (K : ℕ) (δ : ℝ) (n : ℕ) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : ℕ) : Prop :=
  ∀ X : Observable, Gap.Report.Test X 1 → DependsOn X (box r : Set Site) →
    ∃ Y ∈ polynomial ν n (4*r),
      Detect.Displacement.Odd.moment β (K*r) (wall β (K*r) (X - Y)) ≤ δ^6

theorem Near.mono (h : Near K δ n β ν r) (hn : n ≤ l) : Near K δ l β ν r := by
  intro X hX hx
  obtain ⟨Y,hY,hy⟩ := h X hX hx
  exact ⟨Y,Expansion.mono hY hn,hy⟩

private theorem split (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (r : ℕ)
    (hx : Detect.Displacement.Odd.moment β r (wall β r X) ≤ (δ/2)^6)
    (hy : Detect.Displacement.Odd.moment β r (wall β r Y) ≤ (δ/2)^6) :
    Detect.Displacement.Odd.moment β r (wall β r (X + Y)) ≤ δ^6 := by
  have he σ : wall β r (X + Y) σ = wall β r X σ + wall β r Y σ :=
    integral_add (hX.integrable _) (hY.integrable _)
  have hwx : IsBoundedObservable (wall β r X) := (bounded_update hX) _
  have hwy : IsBoundedObservable (wall β r Y) := (bounded_update hY) _
  have hi := ((bounded_pow hwx 6).integrable (freeCube β (2*r)))
  have hj := ((bounded_pow hwy 6).integrable (freeCube β (2*r)))
  have hle σ : |wall β r (X + Y) σ|^6 ≤ 32 * (|wall β r X σ|^6 + |wall β r Y σ|^6) := by
    rw [he]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 6).trans ?_
    exact (add_pow_le (abs_nonneg _) (abs_nonneg _) 6).trans_eq (by norm_num)
  refine (integral_mono ((bounded_pow ((bounded_update (hX.add hY)) _) 6).integrable _)
    ((hi.add hj).const_mul 32) hle).trans ?_
  have hs : (∫ σ, 32 * (|wall β r X σ|^6 + |wall β r Y σ|^6) ∂(freeCube β (2*r)).toMeasure) =
      32 * (Detect.Displacement.Odd.moment β r (wall β r X) +
        Detect.Displacement.Odd.moment β r (wall β r Y)) := by
    rw [integral_const_mul,integral_add hi hj]
    rfl
  refine hs.trans_le ?_
  calc
    _ ≤ 32 * ((δ/2)^6 + (δ/2)^6) := by gcongr
    _ = δ^6 := by ring

theorem near_of_menu (hν : Row β ν) (hK : 17 ≤ K) (hr : 0 < r)
    (hs : ∀ Z : Observable, Measurable Z → DependsOn Z (box (K*r) : Set Site) →
      (∀ σ, |Z σ| ≤ 2) → (∫ σ, |Z σ|^2 ∂ν.toMeasure) ≤ 2*d →
        Detect.Displacement.Odd.moment β (K*r) Z ≤ (δ/2)^6)
    {F : Fin N → Observable} (hF : ∀ j, Gap.Report.Test (F j) 1)
    (hf : ∀ j, DependsOn (F j) (box (3*(4*r)) : Set Site))
    (hp : Infrared.Panel.Predicts ν F (box (K*r) \ box (16*r)) (box r) d)
    (hY : ∀ j, ∃ Y ∈ polynomial ν n (4*r), ∀ k : ℕ, box (3*(4*r)) ⊆ box k →
      sixth (freeCube β k) (F j - Y) ≤ (δ/2)^6) :
    Near K δ n β ν r := by
  have hKr : 17*r ≤ K*r := Nat.mul_le_mul_right r hK
  intro X hX hx
  obtain ⟨j,hj⟩ := hp X hX hx
  obtain ⟨Y,hYm,hy⟩ := hY j
  refine ⟨Y,hYm,?_⟩
  have hxb : IsBoundedObservable X := ⟨hX.1,1,hX.2⟩
  have hfb : IsBoundedObservable (F j) := ⟨(hF j).1,1,(hF j).2⟩
  have hyb := Expansion.bounded hYm
  have hx' : DependsOn X (box (K*r) : Set Site) := dependsOn_box_mono (by omega) hx
  have hf' : DependsOn (F j) (box (K*r) : Set Site) := dependsOn_box_mono (by omega) (hf j)
  have hq := wall_square hν (by omega) hX (hF j) hx' hf' fun Z hZ hz =>
    hj Z hZ (hz.mono (Finset.coe_subset.mpr
      (Finset.sdiff_subset_sdiff le_rfl (Critical.Cut.box_subset (by omega)))))
  have hb : ∀ σ, |(X - F j) σ| ≤ 2 := fun σ => by
    have h₁ := abs_le.mp (hX.2 σ)
    have h₂ := abs_le.mp ((hF j).2 σ)
    rw [Pi.sub_apply,abs_le]
    constructor <;> linarith
  have hd : DependsOn (X - F j) (box (K*r) : Set Site) := fun σ τ he => by
    rw [Pi.sub_apply,Pi.sub_apply,hx' he,hf' he]
  have h₁ := hs (wall β (K*r) (X - F j)) ((bounded_update (hxb.sub hfb)) _).1
    (Detect.Displacement.Report.support (hxb.sub hfb).1 (by omega) hd)
    (Detect.Displacement.Report.estimate _ hb) hq
  have h₂ := (wall_sixth (β := β) (by omega : 0 < K*r) (hfb.sub hyb)).trans
    (hy (2*(K*r)) (Critical.Cut.box_subset (by omega)))
  have he : X - Y = (X - F j) + (F j - Y) := (sub_add_sub_cancel _ _ _).symm
  rw [he]
  exact split (hxb.sub hfb) (hfb.sub hyb) _ h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
