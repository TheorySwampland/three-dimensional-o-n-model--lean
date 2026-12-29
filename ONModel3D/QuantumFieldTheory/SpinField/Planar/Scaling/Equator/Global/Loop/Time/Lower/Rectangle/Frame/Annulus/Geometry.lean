module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Square
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A square and its exterior annulus receive disjoint regular reset regions. -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Set Critical UniqueCFT.Entropy.Sweep
open Contact (openSquare openSquare_open squareUnion squareUnion_window separated_rectangular_collars)

private theorem square_window (z : ℂ) (s : ℝ) : Window (openSquare z s) := by
  simpa only [squareUnion, Finset.mem_singleton, iUnion_iUnion_eq_left] using
    squareUnion_window ({z} : Finset ℂ) s

private theorem square_inside (z : ℂ) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    closure (openSquare z s) ⊆ openSquare z t := by
  intro w hw
  obtain ⟨hre, him⟩ := (mem_closure_square hs).1 hw
  exact ⟨hre.trans_lt hst, him.trans_lt hst⟩

/-- Fit a square and its exterior annulus with disjoint, jointly regular reset regions. -/
theorem annular_geometry (μ : FieldLaw 2) {z : ℂ} {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hab : a < b)
    (hz : closure (openSquare z b) ⊆ openSquare 0 r) :
    ∃ (g : Fin 2 → Halo) (t c d R : ℝ), Halo.Valid g μ t ∧
      a < c ∧ c < d ∧ d < b ∧ r < R ∧ R < 2 * r ∧
      closure (openSquare z a) ⊆ (g 0).hole t ∧
      (closure (openSquare 0 R) \ openSquare z d) ⊆ (g 1).hole t ∧
      closure ((g 0).outer t) ⊆ openSquare z c ∧
      closure ((g 1).outer t) ⊆ openSquare 0 (2 * r) \ closure (openSquare z c) := by
  let c := (2 * a + b) / 3
  let d := (a + 2 * b) / 3
  let m := (c + d) / 2
  let R := 3 * r / 2
  have hac : a < c := by dsimp [c]; linarith only [hab]
  have hcd : c < d := by dsimp [c, d]; linarith only [hab]
  have hdb : d < b := by dsimp [d]; linarith only [hab]
  have hcm : c < m := by dsimp [m]; linarith only [hcd]
  have hmd : m < d := by dsimp [m]; linarith only [hcd]
  have hrr : r < R := by dsimp [R]; linarith only [hr]
  have hRr : R < 2 * r := by dsimp [R]; linarith only [hr]
  have hR : 0 < R := hr.trans hrr
  have hc : 0 < c := ha.trans hac
  let B := closure (openSquare 0 R) \ openSquare z d
  let Y := openSquare 0 (2 * r) \ closure (openSquare z m)
  have hbC : IsClosed B := isClosed_closure.sdiff (openSquare_open _ _)
  have hbW : Window B := ⟨hbC.measurableSet,
    (square_window 0 R).bounded.closure.subset sdiff_subset⟩
  have hbY : closure B ⊆ Y := by
    rw [hbC.closure_eq]
    exact fun _ hp => ⟨square_inside 0 hR hRr hp.1,
      fun hm => hp.2 (square_inside z (hc.trans hcm) hmd hm)⟩
  have hyOpen : IsOpen Y := (openSquare_open _ _).sdiff isClosed_closure
  have hsep : Disjoint (closure (openSquare z c)) (closure Y) := by
    have hy : closure Y ⊆ (openSquare z m)ᶜ := closure_minimal
      (fun _ hp hm => hp.2 (subset_closure hm)) (openSquare_open z m).isClosed_compl
    exact Set.disjoint_left.2 fun _ hx hY => hy hY (square_inside z hc hcm hx)
  obtain ⟨S, T, s, v, hs, hv, hL, hM, _, _, hSX, hTY, hST⟩ :=
    separated_rectangular_collars (square_window z a) hbW (openSquare_open _ _) hyOpen
      (square_inside z ha hac) hbY hsep
  let g₀ : Halo := ⟨S, s, hs⟩
  let g₁ : Halo := ⟨T, v, hv⟩
  let g : Fin 2 → Halo := ![g₀, g₁]
  have hg₀ : g 0 = g₀ := rfl
  have hg₁ : g 1 = g₁ := rfl
  obtain ⟨t, ht, hreg⟩ := Halo.simultaneous μ (fun _ : Unit => g)
  have h₀ := g₀.bounds ht
  have h₁ := g₁.bounds ht
  have hleft : closure (openSquare z a) ⊆ (g 0).hole t := by
    rw [hg₀]
    exact hL.trans (subset_closure.trans h₀.1)
  have hright : B ⊆ (g 1).hole t := by
    rw [hg₁]
    exact subset_closure.trans (hM.trans (subset_closure.trans h₁.1))
  have houter₀ : closure ((g 0).outer t) ⊆ openSquare z c := by
    rw [hg₀]
    exact h₀.2.2.trans (subset_closure.trans hSX)
  have houter₁ : closure ((g 1).outer t) ⊆ Y := by
    rw [hg₁]
    exact h₁.2.2.trans (subset_closure.trans hTY)
  have hzA : z ∈ closure (openSquare z a) := subset_closure (by simp [openSquare, ha])
  have hRB : (R : ℂ) ∈ B := by
    refine ⟨(mem_closure_square hR).2 (by simp [abs_of_pos hR, hR.le]), ?_⟩
    intro hd
    have hw := hz (subset_closure (square_inside z (hc.trans hcd) hdb (subset_closure hd)))
    have hre : |(R : ℂ).re - (0 : ℂ).re| < r := hw.1
    rw [Complex.ofReal_re, Complex.zero_re, sub_zero, abs_of_pos hR] at hre
    exact not_lt_of_ge hrr.le hre
  have hvalid : Halo.Valid g μ t := by
    refine ⟨ht, hreg (), ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨z, hleft hzA⟩
      · exact ⟨(R : ℂ), hright hRB⟩
    · have hpair : Disjoint (closure ((g 0).outer t)) (closure ((g 1).outer t)) := by
        rw [hg₀, hg₁]
        exact hST.mono (h₀.2.2.trans subset_closure) (h₁.2.2.trans subset_closure)
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hpair
      · exact hpair.symm
      · exact (hij rfl).elim
  refine ⟨g, t, c, d, R, hvalid, hac, hcd, hdb, hrr, hRr, hleft, hright, houter₀, ?_⟩
  exact houter₁.trans fun _ hy => ⟨hy.1, fun hx => hy.2 (subset_closure (square_inside z hc hcm hx))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
