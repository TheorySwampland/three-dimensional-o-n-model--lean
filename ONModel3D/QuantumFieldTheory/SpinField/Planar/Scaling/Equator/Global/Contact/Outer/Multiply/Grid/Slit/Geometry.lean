module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Grid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The part of a grid slit inside a union of closed squares consists of
separated strip interiors and small boxes at the crossings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit

open Finset Set
open Loop.Time.Lower.Contact (openSquare squareUnion)
open Recovery.Plane.Hole.Rectangle (coord)

def face (z : ℂ) (r : ℝ) (q : Fin 2) (upper : Bool) : ℝ :=
  coord z q + if upper then r else -r

def faces (S : Finset ℂ) (r : ℝ) (q : Fin 2) : Finset ℝ :=
  (S ×ˢ (Finset.univ : Finset Bool)).image (fun z => face z.1 r q z.2)

theorem face_mem {S : Finset ℂ} {z : ℂ} (hz : z ∈ S) (r : ℝ) (q : Fin 2) (b : Bool) :
    face z r q b ∈ faces S r q :=
  Finset.mem_image.mpr ⟨(z,b),Finset.mem_product.mpr ⟨hz,Finset.mem_univ _⟩,rfl⟩

/-- A grid line never coincides with a parallel square face. -/
def AvoidsFaces (C : Fin 2 → Finset ℝ) (S : Finset ℂ) (r : ℝ) : Prop :=
  ∀ q c, c ∈ C q → c ∉ faces S r q

abbrev Line (C : Fin 2 → Finset ℝ) := Σ q : Fin 2, ↥(C q)

def marks (C : Fin 2 → Finset ℝ) (S : Finset ℂ) (r : ℝ) (q : Fin 2) : Finset ℝ :=
  C q ∪ faces S r q

abbrev Crossing (C : Fin 2 → Finset ℝ) (S : Finset ℂ) (r : ℝ) :=
  Σ j : Line C, ↥(marks C S r (1-j.1))

/-- A width bound measured on either side of one of the grid lines. -/
def band (C : Fin 2 → Finset ℝ) (w : ℝ) : Set ℂ :=
  {x | ∃ q c, c ∈ C q ∧ |coord x q-c| ≤ w}

def strip {C : Fin 2 → Finset ℝ} (S : Finset ℂ) (r w d : ℝ) (j : Line C) : Set ℂ :=
  {x | |coord x j.1-j.2.val| ≤ w ∧
    ∀ k ∈ marks C S r (1-j.1), 2*d ≤ |coord x (1-j.1)-k|}

def crossing {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r : ℝ}
    (w d : ℝ) (j : Crossing C S r) : Set ℂ :=
  {x | |coord x j.1.1-j.1.2.val| ≤ w ∧ |coord x (1-j.1.1)-j.2.val| ≤ 2*d}

theorem band_cover {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r w d : ℝ} {x : ℂ}
    (hx : x ∈ band C w) :
    (∃ j : Line C, x ∈ strip S r w d j) ∨ (∃ j : Crossing C S r, x ∈ crossing w d j) := by
  classical
  obtain ⟨q,c,hc,hw⟩ := hx
  let j : Line C := ⟨q,⟨c,hc⟩⟩
  by_cases h : x ∈ strip S r w d j
  · exact Or.inl ⟨j,h⟩
  · have h' : ¬ ∀ k ∈ marks C S r (1-q), 2*d ≤ |coord x (1-q)-k| := fun ht => h ⟨hw,ht⟩
    obtain ⟨k,hk⟩ := not_forall.mp h'
    have hkm : k ∈ marks C S r (1-q) := by
      by_contra hkm
      exact hk (fun h => (hkm h).elim)
    exact Or.inr ⟨⟨j,⟨k,hkm⟩⟩,hw,(lt_of_not_ge (fun hb => hk (fun _ => hb))).le⟩

private theorem axis_or_other (p q : Fin 2) : p = q ∨ p = 1-q := by
  fin_cases p <;> fin_cases q <;> decide

/-- Points in different regular strips have a coordinate difference of
at least d once their parallel center lines have the indicated margin. -/
theorem strip_pair {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r w d : ℝ}
    (hw : w ≤ d) {j k : Line C}
    (hcenter : j.1 = k.1 → 3*d ≤ |j.2.val-k.2.val|)
    {x y : ℂ} (hx : x ∈ strip S r w d j) (hy : y ∈ strip S r w d k) :
    ∃ q : Fin 2, d ≤ |coord x q-coord y q| := by
  rcases axis_or_other k.1 j.1 with h | h
  · refine ⟨j.1,?_⟩
    have hy' : |coord y j.1-k.2.val| ≤ w := by simpa only [h] using hy.1
    have hx' : |j.2.val-coord x j.1| ≤ w := by exact (abs_sub_comm (coord x j.1) j.2.val) ▸ hx.1
    have h₁ := (abs_sub_le (coord x j.1) (coord y j.1) k.2.val).trans
      (add_le_add (le_refl _) hy')
    have h₂ := (abs_sub_le j.2.val (coord x j.1) k.2.val).trans (add_le_add hx' h₁)
    linarith only [hcenter h.symm,h₂,hw]
  · refine ⟨1-j.1,?_⟩
    have hkm : k.2.val ∈ marks C S r (1-j.1) :=
      Finset.mem_union_left _ (h ▸ k.2.property)
    have hy' : |coord y (1-j.1)-k.2.val| ≤ w := by simpa only [h] using hy.1
    have ht := (abs_sub_le (coord x (1-j.1)) (coord y (1-j.1)) k.2.val).trans
      (add_le_add (le_refl _) hy')
    linarith only [hx.2 _ hkm,ht,hw]

private theorem in_closed_square {S : Finset ℂ} {r : ℝ} {x : ℂ}
    (hx : x ∈ closure (squareUnion S r)) :
    ∃ z ∈ S, ∀ q : Fin 2, |coord x q-coord z q| ≤ r := by
  rw [squareUnion,Finset.closure_biUnion] at hx
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp hx
  let T : Set ℂ := {y | |y.re-z.re| ≤ r ∧ |y.im-z.im| ≤ r}
  have hT : IsClosed T :=
    (isClosed_le (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
      (isClosed_le (Complex.continuous_im.sub continuous_const).abs continuous_const)
  have hsub : openSquare z r ⊆ T := fun _ hy => ⟨hy.1.le,hy.2.le⟩
  have hx' : x ∈ T := closure_minimal hsub hT hx
  refine ⟨z,hz,fun q => ?_⟩
  fin_cases q
  · exact hx'.1
  · exact hx'.2

/-- The strip interiors meet only the inside of a closed square at scale d. -/
theorem strip_exterior {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r w d : ℝ}
    (hd : 0 ≤ d) (hw : w ≤ d) {j : Line C}
    (hface : ∀ c ∈ faces S r j.1, 3*d ≤ |j.2.val-c|)
    {x y : ℂ} (hx : x ∈ strip S r w d j) (hB : x ∈ closure (squareUnion S r))
    (hy : y ∉ closure (squareUnion S r)) :
    ∃ q : Fin 2, d ≤ |coord x q-coord y q| := by
  by_contra! hxy
  obtain ⟨z,hz,hzB⟩ := in_closed_square hB
  have hmargin (q : Fin 2) (b : Bool) : d ≤ |coord x q-face z r q b| := by
    rcases axis_or_other q j.1 with rfl | rfl
    · have h := (abs_sub_le j.2.val (coord x j.1) (face z r j.1 b)).trans
        (add_le_add (by exact (abs_sub_comm (coord x j.1) j.2.val) ▸ hx.1) (le_refl _))
      linarith only [hface _ (face_mem hz r j.1 b),h,hw,hd]
    · have hb : face z r (1-j.1) b ∈ marks C S r (1-j.1) :=
        Finset.mem_union_right _ (face_mem hz r (1-j.1) b)
      linarith only [hx.2 _ hb,hd]
  have hyn (q : Fin 2) : |coord y q-coord z q| < r := by
    obtain ⟨hxl,hxu⟩ := abs_le.mp (hzB q)
    obtain ⟨hyl,hyu⟩ := abs_lt.mp (hxy q)
    have hl := hmargin q false
    have hu := hmargin q true
    change d ≤ |coord x q-(coord z q + -r)| at hl
    change d ≤ |coord x q-(coord z q + r)| at hu
    rw [abs_of_nonneg (by linarith only [hxl])] at hl
    rw [abs_of_nonpos (by linarith only [hxu])] at hu
    exact abs_lt.mpr ⟨by linarith only [hyu,hl],by linarith only [hyl,hu]⟩
  exact hy (subset_closure (mem_iUnion₂.mpr ⟨z,hz,hyn 0,hyn 1⟩))

theorem crossing_coord {C : Fin 2 → Finset ℝ} {S : Finset ℂ} {r w d : ℝ}
    (hd : 0 ≤ d) (hw : w ≤ d) (j : Crossing C S r) {x y : ℂ}
    (hx : x ∈ crossing w d j) (hy : y ∈ crossing w d j) (q : Fin 2) :
    |coord x q-coord y q| ≤ 4*d := by
  rcases axis_or_other q j.1.1 with rfl | rfl
  · have h := (abs_sub_le (coord x j.1.1) j.1.2.val (coord y j.1.1)).trans
      (add_le_add hx.1 (by simpa only [abs_sub_comm] using hy.1))
    linarith only [h,hw,hd]
  · have h := (abs_sub_le (coord x (1-j.1.1)) j.2.val (coord y (1-j.1.1))).trans
      (add_le_add hx.2 (by simpa only [abs_sub_comm] using hy.2))
    linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Slit
end
