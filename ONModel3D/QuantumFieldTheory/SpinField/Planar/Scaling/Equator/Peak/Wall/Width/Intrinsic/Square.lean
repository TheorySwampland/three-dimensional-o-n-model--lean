module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Valid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! One regular pair of squares, chosen for both realizations at once. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Critical Metric Set
open Thermal.Dose.Transport.Physical (Board)
open Loop.Time.Lower.Contact (openSquare squareUnion)
open Loop.Time.Lower.Frame (Halo)
open Planar.Recovery.Plane.Arm.Collar (Codes exists_codes)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {μ : FieldLaw 2} {a : Face μ H} {b : Face μ K}

/-- The availability of two-hole boards for every valid pair and prescribed records. -/
def Prepared (a : Face μ H) : Prop :=
  ∀ (g : Fin 2 → Halo) (t : ℝ), Halo.Valid g μ t →
    ∀ C : Codes μ ((g 0).hole t) ((g 1).hole t),
      ∃ B : Board a.net a.D a.cone ((g 0).hole t) ((g 1).hole t), B.Recorded a.Ω a.j C

private theorem square_bounds (x : ℂ) {d t : ℝ} (hd : 0 < d) (ht : t ∈ Ioo (0:ℝ) 1) :
    let g : Halo := ⟨{x}, d, hd⟩
    ball x d ⊆ g.hole t ∧ closure (g.outer t) ⊆ ball x (4*d) := by
  let g : Halo := ⟨{x}, d, hd⟩
  obtain ⟨h₁, _, h₂⟩ := g.bounds ht
  refine ⟨Subset.trans ?_ (subset_closure.trans h₁), h₂.trans ?_⟩
  · change ball x d ⊆ squareUnion {x} d
    simp only [squareUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    exact ⟨(Complex.abs_re_le_norm (z - x)).trans_lt hz, (Complex.abs_im_le_norm (z - x)).trans_lt hz⟩
  · change squareUnion {x} (2*d) ⊆ ball x (4*d)
    simp only [squareUnion, Finset.mem_singleton, iUnion_iUnion_eq_left]
    intro z hz
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im (z-x)).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    exact (add_lt_add hz.1 hz.2).trans_eq (by linarith)

theorem Prepared.atlas (ha : Prepared a) (hb : Prepared b) : Atlas a b := by
  intro x y d hd hxy
  let g : Fin 2 → Halo := ![⟨{x}, d, hd⟩, ⟨{y}, d, hd⟩]
  obtain ⟨t, ht, hs⟩ := Halo.simultaneous (K := Unit) μ fun _ => g
  have hx : ball x d ⊆ (g 0).hole t ∧ closure ((g 0).outer t) ⊆ ball x (4*d) := square_bounds x hd ht
  have hy : ball y d ⊆ (g 1).hole t ∧ closure ((g 1).outer t) ⊆ ball y (4*d) := square_bounds y hd ht
  have hap : Disjoint (closure ((g 0).outer t)) (closure ((g 1).outer t)) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h₁ : dist x z < 4*d := (dist_comm x z).trans_lt (mem_ball.mp (hx.2 hz))
    have h₂ : dist z y < 4*d := mem_ball.mp (hy.2 hz')
    linarith [dist_triangle x z y]
  have hv : Halo.Valid g μ t := {
    parameter := ht
    smooth := hs ()
    inhabited := fun i => by
      fin_cases i
      · exact ⟨x, hx.1 (mem_ball_self hd)⟩
      · exact ⟨y, hy.1 (mem_ball_self hd)⟩
    apart := fun i k hik => by
      fin_cases i <;> fin_cases k
      · exact absurd rfl hik
      · exact hap
      · exact hap.symm
      · exact absurd rfl hik }
  obtain ⟨C⟩ := exists_codes μ ((g 0).hole t) ((g 1).hole t)
  obtain ⟨B, hB⟩ := ha g t hv C
  obtain ⟨B', hB'⟩ := hb g t hv C
  obtain ⟨U, hu⟩ := exists_agreement hB hB' ((g 0).hole_open t) (hv.inhabited 0)
    ((g 1).hole_open t) (hv.inhabited 1)
  refine ⟨_, _, U, (g 0).hole_open t, (g 1).hole_open t, hx.1, hy.1, ?_, ?_, hu⟩
  · exact subset_closure.trans ((hv.contained 0).trans (subset_closure.trans hx.2))
  · exact subset_closure.trans ((hv.contained 1).trans (subset_closure.trans hy.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
