module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Ultra.Sample
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A variable-width strip in the plane. At every point the
distance to one of a fixed number of centres is at most a fixed
multiple of its local width. Sampling preserves this condition,
with the centres replaced by sites of the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width

open Filter Finset Real StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (place)
open Equator.Prior (flat)
open Loop.Time.Light.Plane (samplePoint)
open Lift (picks)
open Slit (Fits)
open scoped Classical

structure Strip (k l : ℕ) (P Q B : Set ℂ) where
  δ : ℝ
  K : ℝ
  r : ℂ → ℝ
  centres : Finset ℂ
  pos : 0 < δ
  count : centres.card ≤ k
  bounded : ∀ x ∈ P, ‖x‖ ≤ K
  low : ∀ x ∈ P, δ ≤ r x
  high : ∀ x ∈ P, 22*r x < 2^l * δ
  locate : ∀ x ∈ P, ∃ c ∈ centres, dist x c ≤ (k:ℝ) * r x
  apart : ∀ x ∈ P, ∀ y ∈ Q, 22*r x ≤ dist x y
  room : ∀ x ∈ P, ∀ y, dist y x ≤ 20*r x → y ∈ B

def point (s : ℝ) := samplePoint (fun _ => s) 0

theorem lower (s : ℝ) (x y : Sweep.Site) :
    exp (-s) * dist (place x) (place y) ≤ dist (point s x) (point s y) := by
  have he : place (x-y) = place x - place y := by
    ext j
    fin_cases j <;> simp [place]
  rw [point,samplePoint,samplePoint,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le,← map_sub,← he]
  exact mul_le_mul_of_nonneg_left (Strong.place_le _) (exp_pos _).le

theorem upper (s : ℝ) (x y : Sweep.Site) :
    dist (point s x) (point s y) ≤ 2*(exp (-s) * dist (place x) (place y)) :=
  Strong.dist_sample (fun _ => s) 0 x y

variable {k l n : ℕ} {P Q B : Set ℂ} (g : Strip k l P Q B) (s : ℝ)

def width (i : Sweep.Site) := g.r (point s i) / exp (-s)

theorem scale (i : Sweep.Site) : exp (-s) * width g s i = g.r (point s i) :=
  mul_div_cancel₀ _ (exp_pos _).ne'

theorem cover (u : ℕ) :
    Fits (512*k) u (flat ((picks s n P).filter fun i => width g s i < 128*(2*u:ℝ))) := by
  let R : ℝ := exp (-s) * ((256*k:ℝ)*u)
  have h (z : ℂ) : ∃ j : Sweep.Site, (∃ i, dist (point s i) z ≤ R) →
      dist (point s j) z ≤ R := by
    by_cases hz : ∃ i, dist (point s i) z ≤ R
    · exact ⟨hz.choose,fun _ => hz.choose_spec⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using h
  refine ⟨g.centres.image (fun z => place (f z)),card_image_le.trans
    (g.count.trans (Nat.le_mul_of_pos_left _ (by decide))),?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  obtain ⟨z,hz,hd⟩ := g.locate (point s i) (Strong.mem_zone.mp hi).2
  refine ⟨_,mem_image_of_mem _ hz,?_⟩
  have hi' : dist (point s i) z ≤ R := by
    refine hd.trans ?_
    rw [← scale g s i]
    have ht := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw.le (exp_pos (-s)).le) (Nat.cast_nonneg (α := ℝ) k)
    exact ht.trans_eq (by unfold R; ring)
  have hj := hf z ⟨i,hi'⟩
  rw [dist_comm] at hj
  apply le_of_mul_le_mul_left _ (exp_pos (-s))
  refine (lower _ _ _).trans ((dist_triangle _ z _).trans ((add_le_add hi' hj).trans_eq ?_))
  unfold R
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width
end
