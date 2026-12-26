module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Restrict
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Domain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Operator

/-! Masks for a fixed layer and the split into slots needing a frequency gain and bounded local actions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition

/-- A matrix obtained by restricting a row kernel to a common ambient set. -/
def matrix (S : Finset Site) (H : Site → Site → ℝ) (x y : ↥S) : ℝ := H x y

def diagonal (x y : Site) : ℝ := if x = y then 1 else 0

theorem sum_support {ι : Type} [DecidableEq ι] {S T : Finset ι} {F : ι → ℝ}
    (h : ∀ i, F i ≠ 0 → i ∈ S ∧ i ∈ T) : ∑ i ∈ S, F i = ∑ i ∈ T, F i := by
  refine (sum_subset (subset_union_left (s₂ := T)) ?_).trans
    (sum_subset subset_union_right ?_).symm
  · exact fun i _ hi => by_contra fun hn => hi (h i hn).1
  · exact fun i _ hi => by_contra fun hn => hi (h i hn).2

/-- For masked kernels the common ambient set and the row's own cell give
the same sum, including rows outside the mask. -/
theorem rows_eq_act {n : ℕ} {d : Fin n → ℕ} {o : Site} {H : Fin n → Site → Site → ℝ}
    {S : Finset Site} (h : ∀ i, ∀ x ∈ S, ∀ y, H i x y ≠ 0 → y ∈ cell o (d i) x ∧ y ∈ S)
    (F : (Fin n → Site) → ℝ) (x : Fin n → ↥S) :
    rows (fun _ => o) d H F (fun i => (x i).val) =
      act (fun i => matrix S (H i)) (fun y => F (fun i => (y i).val)) x := by
  rw [rows, act]
  refine (sum_support (T := Fintype.piFinset (fun _ => S)) ?_).trans
    (Terminal.domain_sum (fun _ => S) _)
  intro y hy
  have h₁ (i) : H i (x i) (y i) ≠ 0 := by
    intro he
    exact hy (by rw [prod_eq_zero (mem_univ i) he, zero_mul])
  exact ⟨Fintype.mem_piFinset.mpr fun i => (h i _ (x i).property _ (h₁ i)).1,
    Fintype.mem_piFinset.mpr fun i => (h i _ (x i).property _ (h₁ i)).2⟩

variable {A ε b : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}

abbrev Mesh.box (M : Mesh A R r p ε) := front₀ p M.g R R

theorem Mesh.box_subset (M : Mesh A R r p ε) : M.box ⊆ front₀ p 0 R R := by
  intro x hx
  have h := mem_front₀.mp hx
  rw [mem_front₀]
  omega

namespace Band

variable {T : Finset (Fin f)} {l : Fin f → Fin M.B} (D : Band M k b T l)

/-- Mask the output to this slot's chosen layer. All the kernels used here
have the pure volume bound without a diagonal mass. -/
def masked (e : Fin f) (x y : Site) := if x ∈ M.region T l e then D.H e x y else 0

theorem mask_ne {e : Fin f} {x y : Site} (h : D.masked e x y ≠ 0) :
    x ∈ M.region T l e ∧ D.H e x y ≠ 0 := by
  unfold masked at h
  split at h <;> simp_all only [not_false_eq_true, ne_eq, not_true_eq_false, and_self]

theorem mask_row (e) : Local (origin p) (D.d e) (9*b) (D.masked e) := by
  refine ⟨D.positive e, fun x y h => (D.local_row e).support _ _ (D.mask_ne h).2,
    0, .inl rfl, fun x y => ?_⟩
  simp only [masked, ite_self, sub_zero]
  split
  · exact D.estimate _ _ _
  · exact (abs_zero.le.trans ((abs_nonneg _).trans (D.estimate e x y)))

theorem mask_support {e : Fin f} {x y : Site} (h : D.masked e x y ≠ 0) :
    y ∈ cell (origin p) (D.d e) x ∧ y ∈ M.box := by
  have hh := (D.mask_row e).support _ _ h
  exact ⟨hh, M.region_range T l e (D.full e x (D.mask_ne h).1 hh)⟩

def active (e : Fin f) : Prop := 8 * D.d e ≤ M.g

instance (e : Fin f) : Decidable (D.active e) := by unfold active; infer_instance

def preSide (e : Fin f) := if D.active e then D.d e else 1

def before (e : Fin f) := if D.active e then D.masked e else diagonal

def after (e : Fin f) := if D.active e then diagonal else D.masked e

theorem high_before (e) (he : D.active e) :
    High (origin p) (D.preSide e) k (9*b) (D.before e) ∧ 8*D.preSide e ≤ M.g := by
  rw [preSide, before, ite_eq_left he, ite_eq_left he]
  refine ⟨⟨D.mask_row e, fun x m hm => ?_⟩, he⟩
  by_cases hx : x ∈ M.region T l e
  · simpa only [masked, ite_eq_left hx] using (D.narrow e he).kill x m hm
  · simp [masked, hx]

theorem identity_before (e) (he : ¬ D.active e) :
    D.preSide e = 1 ∧ D.before e = diagonal :=
  ⟨ite_eq_right he, ite_eq_right he⟩

theorem before_support (e) (x : Site) (hx : x ∈ M.box) (y : Site)
    (h : D.before e x y ≠ 0) : y ∈ cell (origin p) (D.preSide e) x ∧ y ∈ M.box := by
  unfold preSide before at *
  split_ifs at * with he
  · exact D.mask_support h
  · by_cases he' : x = y
    · subst y
      exact ⟨mem_cell_self _ le_rfl _, hx⟩
    · exact absurd (ite_eq_right he') h

theorem after_bound (hb : 1 ≤ b) (e) : Bound (matrix M.box (D.after e)) (1+9*b) := by
  unfold after
  split
  · refine (Low.identity (origin p) k (show 1 ≤ 9*b by linarith)).toLocal.op_bound _ _
  · exact (D.mask_row e).op_bound _ _

theorem split (e) (x y : ↥M.box) :
    (∑ z, matrix M.box (D.after e) x z * matrix M.box (D.before e) z y) =
      matrix M.box (D.masked e) x y := by
  unfold matrix after before
  split
  · simp [diagonal]
  · simp [diagonal]

theorem act_split {J : Type} [DecidableEq J] [Fintype J]
    (t : J → Fin f) (F : (J → ↥M.box) → ℝ) :
    act (fun a => matrix M.box (D.masked (t a))) F =
      act (fun a => matrix M.box (D.after (t a)))
        (act (fun a => matrix M.box (D.before (t a))) F) := by
  rw [act_comp]
  simp only [D.split]

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
