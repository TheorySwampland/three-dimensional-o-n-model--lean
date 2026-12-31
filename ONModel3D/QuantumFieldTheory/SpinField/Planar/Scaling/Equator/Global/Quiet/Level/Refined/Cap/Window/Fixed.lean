module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Price
import Mathlib.Tactic.Linarith

/-! Freeze the auxiliary circles and refine the grid indefinitely.
A mesh refining the nominal spacing by a factor of two or more
keeps every pair separated by the original three strips. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (tile index Resolves algebra envelope wide sheets strip grid)
open Refined.Parity (Far)
open Refined.Reading (Mesh)
open Belt (Nested)

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {D : ι → Set ℂ} {a δ : ℝ} {c : ℂ} {j k : ι}

omit [DecidableEq ι] in
private theorem close (ha : 0 < a) (hd : 2*a ≤ δ) (h : (Cell.strip D c a).close j k) :
    (Cell.strip D c δ).close j k := by
  have ht : 0 < δ := by linarith only [ha,hd]
  have hi := Cell.strip_bounds D c ht j
  have hk := Cell.strip_bounds D c ht k
  have hv := abs_le.mp (Cell.strip_close ha h)
  constructor
  · by_contra! hh
    have he : ((Cell.strip D c δ).label k : ℝ)+2 ≤ (Cell.strip D c δ).label j := by
      exact_mod_cast (show (Cell.strip D c δ).label k + 2 ≤ (Cell.strip D c δ).label j by omega)
    linarith only [mul_le_mul_of_nonneg_right he ht.le,hi.1,hk.2,hv.2,hd]
  by_contra! hh
  have he : ((Cell.strip D c δ).label j : ℝ)+2 ≤ (Cell.strip D c δ).label k := by
    exact_mod_cast (show (Cell.strip D c δ).label j + 2 ≤ (Cell.strip D c δ).label k by omega)
  linarith only [mul_le_mul_of_nonneg_right he ht.le,hi.2,hk.1,hv.1,hd]

omit [DecidableEq ι] in
theorem finer (ha : 0 < a) (hd : 2*a ≤ δ) (h : (Cell.grid D δ).separated j k) :
    (Cell.grid D a).separated j k :=
  fun he => h ⟨close ha hd he.1,close ha hd he.2.1,close ha hd he.2.2⟩

variable {I S : Finset (Finset ι)} {u : ℝ}

theorem shrink (ha : 0 < a) (hd : 2*a ≤ δ)
    (h : Far (wide u δ D) (sheets u δ D) I S) : Far (wide u a D) (sheets u a D) I S := by
  intro i hi j hj
  obtain ⟨hw,hs⟩ := h i hi j hj
  refine ⟨⟨hw.1,fun z hz w h' => ?_⟩,finer ha hd hs⟩
  exact lt_of_le_of_lt (by linarith only [ha,hd] : 3*(a/8) ≤ 3*(δ/8)) (hw.2 z hz w h')

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {b i o : ℝ}
    {f : Finset (Finset ι) → ℝ}

theorem coarse (m : Mesh M x Ω u a D f) (hd : 2*a ≤ δ) (hs : 24*δ ≤ 1) :
    Mesh M x Ω u δ D f := by
  have ha := m.step
  refine ⟨m.chart,m.ratio,by linarith only [ha,hd],hs,fun j z hz w hw =>
    (m.fine j z hz w hw).trans (by linarith only [ha,hd]),
    ⟨m.tested.base,m.tested.unit,?_⟩,m.ordinary⟩
  intro U A B h
  apply m.tested.reads
  refine ⟨trivial,h.left,h.right,fun j hj k hk => ⟨(h.apart j hj k hk).1,fun z hz w hw => ?_⟩⟩
  exact lt_of_le_of_lt (by linarith only [ha,hd] : 3*(a/8) ≤ 3*(δ/8))
    ((h.apart j hj k hk).2 z hz w hw)

theorem fixed (m : Mesh M x Ω u a D f) (g : Pair M u c b δ i o) (hd : 2*a ≤ δ)
    (d : Resolves (envelope u) D (ball c i)) (e : Resolves (envelope u) D (ball c b))
    (r : Resolves (envelope u) D (ball c o)) :
    let J := index (envelope u) D
    Nested (algebra M (envelope u) D) (J (ball c i)) (J (ball c b)) (J (ball c o)) ∧
      Far (wide u a D) (sheets u a D) (J (ball c i)) (J (ball c b))ᶜ ∧
      Far (wide u a D) (sheets u a D) (J (ball c o))ᶜ (J (ball c b) \ J (ball c i)) := by
  have h := coarse m hd g.small
  obtain ⟨hi,ho⟩ := g.far h d e r
  exact ⟨g.nested h d e r,shrink m.step hd hi,shrink m.step hd ho⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
