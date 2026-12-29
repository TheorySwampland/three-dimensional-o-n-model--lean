module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update

/-! The initial wall price for any fixed order of differences comes
from the price of the undifferentiated point. Its translated copies
fit in the larger cube with room for the free comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory NonGaussian
open StatisticalMechanics (move)
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Shell.Slide (bounded_shift)
open Stress.Fixed.Construction (boxWord prediction_sub_le_of_integrable cubeWall)
open Stress.Fixed.Construction.Displacement (differences step step_mem add_mem origin_mem)
open Stress.Fixed.Construction.WallGate (Cost cost_inner)
open Stress.Fixed.Gap.Infinity (product_price)
open Stress.Fixed.Gap.Compact (ApartAt)
open QFTInfra.LatticeMaximalCorrelation (incr shift_zero shift_shift shift_incr)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveReading

variable {X : Observable} {a r : ℕ} {K : ℝ}

theorem one_copy (hk : 0 < K)
    (hc : Cost betaChi (box (4*a)) (box a) (cubeWall (4*a)) K)
    (ha : 0 < a) (hX : IsBoundedObservable X) (hx : DependsOn X (box a : Set Site))
    {u : Site} {w : ℕ} (hu : u ∈ box w) (hw : w+4*a < r) :
    prediction (moveReading u X) r ≤ K * prediction X a := by
  let z : Fin 1 → Site := fun _ => u
  have he : ApartAt z (fun _ => a) := fun i j hij => (hij (Subsingleton.elim i j)).elim
  have hg : ∀ i, move (z i) (box (4*a)) ⊆ box (r-1) := by
    intro i v hv
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
    exact Critical.Cut.box_subset (by omega : w+4*a ≤ r-1) (add_mem hu hy)
  have hp := product_price (X := fun _ => X) he (fun _ => ha) (by omega : 0 < r)
    hg hk (fun _ => hc) (fun _ => hX) (fun _ => hx)
  have hy : boxWord z (fun _ => X) = moveReading u X := by
    funext σ
    rw [boxWord,Fin.prod_univ_one]
    rfl
  simpa only [hy,pow_one,Fin.prod_univ_one] using hp

theorem differences_seed (ht : Current.BoundedTwist) :
    ∃ K > (0:ℝ), ∀ {a r : ℕ} {X : Observable}, 2 ≤ a → IsBoundedObservable X →
      DependsOn X (box a : Set Site) → ∀ I : List (Fin 3), I.length+4*a < r →
        prediction (differences I X) r ≤ 2^I.length * (K * prediction X a) := by
  obtain ⟨K,hK,hc⟩ := cost_inner ht
  refine ⟨K,hK,?_⟩
  intro a r X ha hX hx I hI
  have hu (J : List (Fin 3)) {w : ℕ} {u : Site} (hu : u ∈ box w)
      (hw : w + J.length + 4*a < r) :
      prediction (moveReading u (differences J X)) r ≤ 2^J.length * (K * prediction X a) := by
    induction J generalizing w u with
    | nil =>
      rw [List.length_nil,pow_zero,one_mul,differences]
      exact one_copy hK (hc _ ha) (by omega) hX hx hu (by simp only [List.length_nil] at hw; omega)
    | cons i J ih =>
      rw [List.length_cons] at hw
      have hb := differences_bounded hX J
      rw [differences,shift_incr]
      change prediction (moveReading (step i) (moveReading u (differences J X)) -
        moveReading u (differences J X)) r ≤ _
      rw [shift_shift]
      have h₁ := bounded_shift hb (step i + u)
      have h₂ := bounded_shift hb u
      refine (prediction_sub_le_of_integrable (by omega) h₁.1 h₂.1
        (h₁.integrable _) (h₂.integrable _)).trans ?_
      refine (add_le_add (ih (add_mem (step_mem i) hu) (by omega)) (ih hu (by omega))).trans_eq ?_
      rw [List.length_cons,pow_succ]
      ring
  simpa only [shift_zero] using hu I (origin_mem 0) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
