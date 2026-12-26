module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Geometry.Depth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Polynomial

/-! Completing the parity cells without crossing a dyadic boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Terminal

variable {o x y : Site} {p : ℤ} {g d w W r R : ℕ} {A : ℝ} {S : Finset Site}

/-- Complete the parity cells intersecting a prescribed set of sites. -/
def complete (o : Site) (d : ℕ) (S : Finset Site) : Finset Site := S.biUnion (cell o d)

theorem mem_complete : y ∈ complete o d S ↔ ∃ x ∈ S, y ∈ cell o d x := mem_biUnion

theorem subset_complete (o : Site) (hd : 1 ≤ d) (S : Finset Site) :
    S ⊆ complete o d S :=
  fun x hx => mem_complete.mpr ⟨x, hx, mem_cell_self o hd _⟩

theorem complete_full (h : x ∈ complete o d S) : cell o d x ⊆ complete o d S := by
  obtain ⟨z, hz, hx⟩ := mem_complete.mp h
  exact fun y hy => mem_complete.mpr ⟨z, hz, mem_cell_trans hx hy⟩

theorem full_divisor (h : ∀ x ∈ S, cell o d x ⊆ S) (hw : 1 ≤ d) (hwd : w ∣ d)
    (x : Site) (hx : x ∈ S) : cell o w x ⊆ S := by
  obtain ⟨n, hn⟩ := hwd
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero fun he => by simp [he] at hn; omega
  refine (le_trans ?_ (show cell o d x ⊆ S from h x hx))
  rw [hn]
  exact cell_subset_mul _ _ hn' _

/-- A single common grid for the ordinary layers and the exception. -/
def origin (p : ℤ) : Site := ![p,0,0]

/-- At a dyadic boundary every subdivision cell lies entirely on one side. -/
theorem cell_depth (hx : y ∈ cell (origin p) d x) (hd : d ∣ w) (hw : 1 ≤ w)
    (h : p + w ≤ x 0 ∧ x 0 < p + 2 * w) :
    p + w ≤ y 0 ∧ y 0 < p + 2 * w := by
  obtain ⟨n, hn⟩ := hd
  have hn' : 1 ≤ n := Nat.pos_of_ne_zero fun he => by simp [he] at hn; omega
  have hy : y ∈ cell (origin p) w x := by
    rw [hn]
    exact cell_subset_mul _ _ hn' _ hx
  have he : (x 0 - p) / w = 1 :=
    (grid_interval hw).mp (by rw [mul_one]; omega)
  have hh : (y 0 - p) / w = 1 := ((mem_cell.mp hy).2.1 0).trans he
  have hh' := (grid_interval hw).mpr hh
  rw [mul_one] at hh'
  omega

/-- The output sites in one layer, with no overlap at the dyadic boundary. -/
def strip (p : ℤ) (w R : ℕ) : Finset Site :=
  (front₀ p w (2*w) R).filter fun x => x 0 < p + 2*w ∧ |x 1| ≤ R ∧ |x 2| ≤ R

theorem mem_strip : x ∈ strip p w R ↔
    p + w ≤ x 0 ∧ x 0 < p + 2*w ∧ |x 1| ≤ R ∧ |x 2| ≤ R := by
  rw [strip, mem_filter, mem_front₀]
  push_cast
  omega

theorem complete_strip (hw : 1 ≤ w) (hwR : w ≤ R) (hd : d ∣ w) (hd' : d ≤ w)
    (hy : y ∈ complete (origin p) d (strip p w R)) :
    y ∈ front₀ p w (2*w) R ∧ y 0 < p + 2 * w := by
  obtain ⟨x, hx, h⟩ := mem_complete.mp hy
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_strip.mp hx
  have hn := cell_depth h hd hw ⟨h₁, h₂⟩
  have h₅ := abs_lt.mp (cell_dist h 1)
  have h₆ := abs_lt.mp (cell_dist h 2)
  rw [mem_front₀]
  simp only [abs_le] at *
  push_cast
  omega

/-- The sites of the mirror itself are retained as additional coarse coordinates. -/
def surface (A : ℝ) (R r : ℕ) (p : ℤ) : Finset Site :=
  (zone A R r p False).filter fun x => x 0 = p

open scoped Classical

theorem ordinary_zone (hx : x ∈ zone A R r p False) :
    x ∈ front₀ p 0 (R/2) R ∧ |x 1| ≤ R ∧ |x 2| ≤ R ∧
      (p:ℝ) + gap A R r / 16 ≤ x 0 ∧ (x 0:ℝ) ≤ p + 4 * length A R r := by
  simpa only [zone, mem_filter, ite_false] using hx

theorem exceptional_zone (hx : x ∈ zone A R r p True) :
    x ∈ front₀ p 0 (R/2) R ∧ |x 1| ≤ R ∧ |x 2| ≤ R ∧
      (p:ℝ) + gap A R r / 16 ≤ x 0 ∧ (p:ℝ) + 2 * length A R r ≤ x 0 := by
  simpa only [zone, mem_filter, ite_true] using hx

theorem face_front : surface A R r p ⊆ front₀ p 0 0 R := by
  intro x hx
  obtain ⟨hx, he⟩ := mem_filter.mp hx
  have hx' := mem_front₀.mp (ordinary_zone hx).1
  rw [mem_front₀]
  omega

theorem Scales.face_full (h : Scales A R r g W) (hx : x ∈ surface A R r p) :
    cell (origin p) g x ⊆ surface A R r p := by
  obtain ⟨hz, he⟩ := mem_filter.mp hx
  have hl := (ordinary_zone hz).2.2.2.1
  rw [he] at hl
  rw [h.face (by linarith [gap_nonneg A R r]), cell_one]
  exact singleton_subset_iff.mpr hx

theorem Scales.cover (h : Scales A R r g W) (hx : x ∈ zone A R r p False) :
    x ∈ surface A R r p ∨ ∃ l, x ∈ strip p (depth g W l) R := by
  by_cases hx₀ : x 0 = p
  · exact .inl (mem_filter.mpr ⟨hx, hx₀⟩)
  obtain ⟨hx', h₁, h₂, hl, hu⟩ := ordinary_zone hx
  have hn := (mem_front₀.mp hx').1
  let n := (x 0 - p).toNat
  have he : (n:ℤ) = x 0 - p := Int.toNat_of_nonneg (by omega)
  have he' : (n:ℝ) = x 0 - (p:ℝ) := by exact_mod_cast he
  have hg : g ≤ n := (h.lower n (by linarith)).resolve_left (by omega)
  have hw : n < 2 * W := by
    have : (n:ℝ) < 2 * W := by linarith [h.far]
    exact_mod_cast this
  obtain ⟨l, h₃, h₄⟩ := depth_cover h.first hg hw h.last_eq
  exact .inr ⟨l, mem_strip.mpr ⟨by omega, by omega, h₁, h₂⟩⟩

theorem Scales.exception (h : Scales A R r g W) :
    complete (origin p) g (zone A R r p True) ⊆ front₀ p g R R := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_complete.mp hy
  obtain ⟨hx, h₁, h₂, _, hl⟩ := exceptional_zone hx
  have hg : p + (2:ℤ)*g ≤ x 0 := by
    have hh := h.near
    have : (p:ℝ) + 2*g ≤ x 0 := by linarith
    exact_mod_cast this
  have hu := (mem_front₀.mp hx).2.1
  have h₀ := abs_lt.mp (cell_dist hxy 0)
  have h₃ := abs_lt.mp (cell_dist hxy 1)
  have h₄ := abs_lt.mp (cell_dist hxy 2)
  rw [mem_front₀]
  have hh := h.small
  have hw := h.le
  simp only [abs_le] at *
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
