module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Position.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Cross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Strict coordinate separation for the four-hole frame and its five-hole refinement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Contact (openSquare)

theorem Tile.frame_bounds {P : Tile} {r : ℝ} (hP : closure P.large ⊆ openSquare 0 (2*r)) :
    -2*r < P.z.re-2*P.d ∧ P.z.re+2*P.d < 2*r ∧
      -2*r < P.z.im-2*P.d ∧ P.z.im+2*P.d < 2*r := by
  have ht (a b : ℝ) (ha : |a-P.z.re| ≤ 2*P.d) (hb : |b-P.z.im| ≤ 2*P.d) :
      |a| < 2*r ∧ |b| < 2*r := by
    have hm : (⟨a,b⟩ : ℂ) ∈ closure P.large :=
      (mem_closure_square (mul_pos two_pos P.pos)).mpr ⟨ha,hb⟩
    have he := hP hm
    change |a-0| < 2*r ∧ |b-0| < 2*r at he
    simpa only [sub_zero] using he
  have hx₁ := (ht (P.z.re-2*P.d) P.z.im
    (by rw [abs_le]; constructor <;> linarith [P.pos])
    (by rw [abs_le]; constructor <;> linarith [P.pos])).1
  have hx₂ := (ht (P.z.re+2*P.d) P.z.im
    (by rw [abs_le]; constructor <;> linarith [P.pos])
    (by rw [abs_le]; constructor <;> linarith [P.pos])).1
  have hy₁ := (ht P.z.re (P.z.im-2*P.d)
    (by rw [abs_le]; constructor <;> linarith [P.pos])
    (by rw [abs_le]; constructor <;> linarith [P.pos])).2
  have hy₂ := (ht P.z.re (P.z.im+2*P.d)
    (by rw [abs_le]; constructor <;> linarith [P.pos])
    (by rw [abs_le]; constructor <;> linarith [P.pos])).2
  exact ⟨by linarith only [(abs_lt.mp hx₁).1], (abs_lt.mp hx₂).2,
    by linarith only [(abs_lt.mp hy₁).1], (abs_lt.mp hy₂).2⟩

/-- Each of the four original holes lies on one side of a line separating it from the other three. -/
theorem big_single (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    ∃ dir, (∀ j : Fin 4, j ≠ i → (big r hr i).Before dir (big r hr j)) ∨
      (∀ j : Fin 4, j ≠ i → (big r hr j).Before dir (big r hr i)) := by
  fin_cases i
  · refine ⟨false, Or.inr fun j hj => ?_⟩
    fin_cases j <;> simp [Tile.Before, big] at hj ⊢ <;> linarith only [hr]
  · refine ⟨false, Or.inl fun j hj => ?_⟩
    fin_cases j <;> simp [Tile.Before, big] at hj ⊢ <;> linarith only [hr]
  · refine ⟨true, Or.inl fun j hj => ?_⟩
    fin_cases j <;> simp [Tile.Before, big] at hj ⊢ <;> linarith only [hr]
  · refine ⟨true, Or.inr fun j hj => ?_⟩
    fin_cases j <;> simp [Tile.Before, big] at hj ⊢ <;> linarith only [hr]

theorem big_pairwise (r : ℝ) (hr : 0 < r) {i j : Fin 4} (hij : i ≠ j) :
    ∃ dir, (big r hr i).Before dir (big r hr j) ∨ (big r hr j).Before dir (big r hr i) := by
  obtain ⟨dir,h⟩ := big_single r hr i
  exact ⟨dir,h.imp (fun h => h j hij.symm) (fun h => h j hij.symm)⟩

theorem cut_pairwise (r : ℝ) (hr : 0 < r) {P Q : Tile}
    (hP : closure P.large ⊆ openSquare 0 (2*r))
    (hQ : closure Q.large ⊆ openSquare 0 (2*r)) {high : Bool} (hPQ : P.Before high Q)
    {i j : Fin 5} (hij : i ≠ j) :
    ∃ dir, (cut r hr P Q i).Before dir (cut r hr P Q j) ∨
      (cut r hr P Q j).Before dir (cut r hr P Q i) := by
  obtain ⟨hPx₁,hPx₂,hPy₁,hPy₂⟩ := P.frame_bounds hP
  obtain ⟨hQx₁,hQx₂,hQy₁,hQy₂⟩ := Q.frame_bounds hQ
  fin_cases i <;> fin_cases j <;> simp at hij
  all_goals
    first
    | exact ⟨high, Or.inl hPQ⟩
    | exact ⟨high, Or.inr hPQ⟩
    | refine ⟨false, Or.inl ?_⟩
      simp [Tile.Before, cut, big]
      linarith [hr]
    | refine ⟨false, Or.inr ?_⟩
      simp [Tile.Before, cut, big]
      linarith [hr]
    | refine ⟨true, Or.inl ?_⟩
      simp [Tile.Before, cut, big]
      linarith [hr]
    | refine ⟨true, Or.inr ?_⟩
      simp [Tile.Before, cut, big]
      linarith [hr]

/-- The selected inner and exterior holes are jointly separated from each remaining hole. -/
theorem cut_split (r : ℝ) (hr : 0 < r) {P Q : Tile}
    (hP : closure P.large ⊆ openSquare 0 (2*r))
    (hQ : closure Q.large ⊆ openSquare 0 (2*r)) {high : Bool} (hPQ : P.Before high Q)
    (j : Fin 5) (hj : j ∉ splitPair high) :
    ∃ dir, (∀ i ∈ splitPair high, (cut r hr P Q i).Before dir (cut r hr P Q j)) ∨
      (∀ i ∈ splitPair high, (cut r hr P Q j).Before dir (cut r hr P Q i)) := by
  obtain ⟨hPx₁,hPx₂,hPy₁,hPy₂⟩ := P.frame_bounds hP
  obtain ⟨hQx₁,hQx₂,hQy₁,hQy₂⟩ := Q.frame_bounds hQ
  cases high <;> fin_cases j <;> simp [splitPair] at hj
  · refine ⟨false, Or.inl fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi
    · exact hPQ
    · simp [Tile.Before, cut, big]
      linarith [hr]
  · refine ⟨true, Or.inr fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi <;>
      simp [Tile.Before, cut, big] <;> linarith [hr]
  · refine ⟨true, Or.inl fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi <;>
      simp [Tile.Before, cut, big] <;> linarith [hr]
  · refine ⟨true, Or.inl fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi
    · exact hPQ
    · simp [Tile.Before, cut, big]
      linarith [hr]
  · refine ⟨false, Or.inr fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi <;>
      simp [Tile.Before, cut, big] <;> linarith [hr]
  · refine ⟨true, Or.inl fun i hi => ?_⟩
    fin_cases i <;> simp [splitPair] at hi <;>
      simp [Tile.Before, cut, big] <;> linarith [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
