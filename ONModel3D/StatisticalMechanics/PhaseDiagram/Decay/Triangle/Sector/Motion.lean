module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Quad

/-! The signed permutations that take the six directions to the first axis preserve
the sources, the Laplacian and the defect, non-gaussianity/arrival/side.md, covering of
the whole annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector

open MeasureTheory
open Duration (Window)
open Infrared (scalarLaplace scalarLaplace_apply)
open Radial (rad)
open Ratio (IsSource defect)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The signed permutation that exchanges the direction `s` with the first axis. -/
def turn (s : Fin 6) : Site → Site :=
  signedPermutation (Equiv.swap 0 (side s)) fun _ => sign s

theorem turn_apply (s : Fin 6) (x : Site) (k : Fin 3) :
    turn s x k = sign s * x (Equiv.swap 0 (side s) k) := rfl

theorem turn_zero (s : Fin 6) (x : Site) : turn s x 0 = sign s * x (side s) := by
  rw [turn_apply, Equiv.swap_apply_left]

theorem turn_turn (s : Fin 6) : Function.Involutive (turn s) := fun x => by
  ext k
  rw [turn_apply, turn_apply, Equiv.swap_apply_self, ← mul_assoc, sign_mul, one_mul]

theorem turn_add (s : Fin 6) (x y : Site) : turn s (x + y) = turn s x + turn s y := by
  ext k
  simp only [turn_apply, Pi.add_apply, mul_add]

theorem turn_sub (s : Fin 6) (x y : Site) : turn s (x - y) = turn s x - turn s y := by
  ext k
  simp only [turn_apply, Pi.sub_apply, mul_sub]

theorem rad_turn (s : Fin 6) (x : Site) : rad (turn s x) = rad x := by
  have h (x : Site) : rad (turn s x) ≤ rad x := Radial.rad_le_iff.mpr fun k => by
    have h1 : (sign s).natAbs = 1 := by rcases sign_or s with h | h <;> rw [h] <;> rfl
    rw [turn_apply, Int.natAbs_mul, h1, one_mul]
    exact Radial.natAbs_le_rad x _
  exact (h x).antisymm (by simpa only [turn_turn s x] using h (turn s x))

theorem map_apply (s : Fin 6) (f : Window) (x : Site) :
    f.mapDomain (turn s) x = f (turn s x) := by
  have h := Finsupp.mapDomain_apply_of_injective (turn_turn s).injective f (turn s x)
  rwa [turn_turn s x] at h

theorem turn_step (s : Fin 6) (k : Fin 3) :
    turn s (Infrared.step k) = sign s • Infrared.step (Equiv.swap 0 (side s) k) := by
  ext m
  rw [turn_apply, Pi.smul_apply, smul_eq_mul, Radial.step_apply, Radial.step_apply]
  simp only [Equiv.swap_apply_eq_iff]

theorem laplace_map (s : Fin 6) (f : Window) :
    (scalarLaplace f).mapDomain (turn s) = scalarLaplace (f.mapDomain (turn s)) := by
  ext x
  rw [map_apply, scalarLaplace_apply, scalarLaplace_apply,
    ← Equiv.sum_comp (Equiv.swap 0 (side s))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_apply, turn_add, turn_sub, turn_step]
  rcases sign_or s with h | h
  · simp only [h, one_smul]
  · simp only [h, neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring

theorem mem_map {s : Fin 6} {f : Window} {x : Site}
    (hx : x ∈ (f.mapDomain (turn s)).support) : turn s x ∈ f.support := by
  rw [Finsupp.mem_support_iff] at hx ⊢
  rwa [map_apply] at hx

theorem source_map (s : Fin 6) {p : Window} {r : ℕ} (hp : IsSource p r) :
    IsSource (p.mapDomain (turn s)) r where
  nonneg x := by
    have h : (0:ℝ) ≤ p (turn s x) := hp.nonneg (turn s x)
    rwa [← map_apply] at h
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact hp.total
  support x hx := by
    have h := hp.support (mem_map hx)
    rw [Radial.mem_box_iff] at h ⊢
    rwa [rad_turn] at h

/-- The state is invariant under the symmetries of the cube. -/
theorem defect_map (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s : Fin 6)
    (p f g : Window) : defect i j ν (p.mapDomain (turn s)) (f.mapDomain (turn s))
      (g.mapDomain (turn s)) = defect i j ν p f g := by
  obtain ⟨hr, hs, _⟩ := Current.signed h
  rw [defect_form hs hij, defect_form hs hij]
  exact congrArg _ (Fourth.form_map (hr.cubic _ _ fun _ => sign_or s) p p f g)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector
end
