module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

/-! Lattice chains at the cells of a ray converge to the mixed differences of
the inserted limit on the ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S} {u : ℕ → ℕ} {t : ℝ}
    {P Q : FieldLaw 2} {n : ℕ} {E : Heat.SingleBond}

theorem position_add (a : Spacing) (b w : Site) :
    position a (b + w) = position a b + position a w := by
  funext i
  simp [position,mul_add]

theorem norm_position (a : Spacing) (x : Site) : ‖position a x‖ = a.val * ‖x‖ := by
  have he : position a x = a.val • (fun i => (x i : ℝ)) := rfl
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos a.property]
  congr 1

theorem cell_near (a : Spacing) (y : Point 2) : ‖position a (cell a y) - y‖ ≤ a.val := by
  rw [← dist_eq_norm]
  exact rounded_dist a y

theorem cell_norm (a : Spacing) (y : Point 2) : a.val * ‖cell a y‖ ≤ ‖y‖ + a.val := by
  rw [← norm_position]
  have h := norm_le_norm_add_norm_sub' (position a (cell a y)) y
  linarith only [h,cell_near a y]

theorem cell_dist (a : Spacing) (y z : Point 2) :
    dist y z ≤ a.val * dist (cell a y) (cell a z) + 2 * a.val := by
  have he : a.val * dist (cell a y) (cell a z) =
      dist (position a (cell a y)) (position a (cell a z)) := by
    rw [dist_eq_norm,dist_eq_norm,← norm_position]
    congr 1
    funext i
    simp [position,mul_sub]
  rw [he]
  have h₁ := dist_triangle4 y (position a (cell a y)) (position a (cell a z)) z
  have h₂ := cell_near a y
  have h₃ := cell_near a z
  rw [← dist_eq_norm] at h₂ h₃
  rw [dist_comm] at h₂
  linarith only [h₁,h₂,h₃]

theorem path_norm (w : Site) : (path w : ℝ) ≤ 3 * ‖w‖ := by
  have h (i : Fin 3) : ((w i).natAbs : ℝ) ≤ ‖w‖ := by
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm w i)
    rw [Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs]
  unfold path
  push_cast
  linarith only [h 0,h 1,h 2]

/-- Lattice chains converge to mixed differences on the ray. -/
theorem chain_limit (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (he : Heat.Insertion h E) (s : Fin n → Bool) {y : Config 2 n} (hy : Function.Injective y)
    (z V : Point 2) (d : Fin 3) (l : List ℝ) (x : ℝ)
    (hv : ∀ x' : ℝ, x ≤ x' → x' ≤ x + l.sum → ∀ i, z + x' • V ≠ y i) (hl : ∀ η ∈ l, 0 < η)
    (b : ℕ → Site)
    (hx : Tendsto (fun i => position (reciprocal (u i) (h.pos i)) (b i)) atTop (𝓝 (z + x • V))) :
    Tendsto (fun i => paired ν S p (Reheat.row (Unit.T ν) t (u i)) (u i) (h.pos i) s
      (fun j => cell (reciprocal (u i) (h.pos i)) (y j))
      (chain (l.map fun η => cell (reciprocal (u i) (h.pos i)) (η • V))
        (centered (Reheat.row (Unit.T ν) t (u i)) d)) (b i)) atTop
      (𝓝 (mixed l (fun x => E n s y (z + x • V) 0) x)) := by
  have hrow := h.strict.tendsto_atTop.eventually (eventual_row hν hp hb t)
  have hz := Ratio.tendsto_atBot_of_vanishing (vanishing_reciprocal h.strict h.pos)
  induction l generalizing x b with
  | nil =>
    have hpos : Tendsto (fun i => position (reciprocal (u i) (h.pos i)) ∘
        fun j => cell (reciprocal (u i) (h.pos i)) (y j)) atTop (𝓝 y) :=
      tendsto_pi_nhds.mpr fun j => (tendsto_rounded (y j)).comp hz
    have hl := he n s y (z + x • V) hy (hv x le_rfl (by simp)) 0 le_rfl id
      (fun i j => cell (reciprocal (u i) (h.pos i)) (y j)) b (fun _ => 0) tendsto_id hpos hx
      (tendsto_const_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 from le_rfl)) d
    refine hl.congr' ?_
    filter_upwards [hrow] with i hi
    have hμ := hi t ⟨ht.le,le_rfl⟩
    simp only [List.map_nil,chain]
    rw [paired_bond hμ,Heat.inserted,add_zero]
    rfl
  | cons η l ih =>
    have hη := hl η List.mem_cons_self
    have hl' : ∀ η ∈ l, 0 < η := fun η h => hl η (List.mem_cons_of_mem _ h)
    have hs : 0 ≤ l.sum := List.sum_nonneg fun η h => (hl' η h).le
    rw [List.sum_cons] at hv
    let w (i : ℕ) := cell (reciprocal (u i) (h.pos i)) (η • V)
    have hw : Tendsto (fun i => position (reciprocal (u i) (h.pos i)) (b i + w i)) atTop
        (𝓝 (z + (x+η) • V)) := by
      simp only [position_add]
      have := hx.add ((tendsto_rounded (η • V)).comp hz)
      rwa [add_assoc,← add_smul] at this
    have h₁ := ih (x+η) (fun x' h h' => hv x' (by linarith only [h,hη]) (by linarith only [h'])) hl'
      (fun i => b i + w i) hw
    have h₂ := ih x (fun x' h h' => hv x' h (by linarith only [h',hη])) hl' b hx
    refine (h₁.sub h₂).congr fun i => ?_
    have hJ := paired_reading (ν := ν) (S := S) (p := p) (Reheat.row (Unit.T ν) t (u i)) (u i)
      (h.pos i) s (fun j => cell (reciprocal (u i) (h.pos i)) (y j))
    have hc : Continuous (chain (l.map fun η => cell (reciprocal (u i) (h.pos i)) (η • V))
        (centered (Reheat.row (Unit.T ν) t (u i)) d)) :=
      chain_continuous (centered_continuous _ d) _
    rw [List.map_cons,chain,along,hJ.sub _ _ _ (move_continuous hc _) hc,hJ.move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Difference
