module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Layer

/-! The first entrance to the double box is a real physical jump,
also when the source is a contracted set. The only jumps whose geometry
is used have an endpoint in that box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V] [DecidableEq V] (g : Bridge.Graph V E)
    (p : V → Site) (x : V) (S : Finset V) (s : ℕ)

/-- Geometry in coordinates relative to the center of the field. -/
structure Local : Prop where
  inner : ∀ i ∈ S, p i ∈ box s
  outer : p x ∉ box (3*s)
  step : ∀ i j, g.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1

def target (z : Site) (r : ℕ) (i : Option V) : Prop := i.elim False (fun j => p j - z ∈ box r)

/-- Every admissible translate has a triple box inside the test region
and an L-fold box missing the field. -/
def collar (L s r : ℕ) : Finset Site :=
  (box (3*s)).filter (fun z => ‖z‖ + 3*r ≤ 3*s ∧ (s : ℝ) + L*r < ‖z‖)

variable {g p x S s} {L r : ℕ} {t : ℝ} {w : List (Option V)}

theorem Local.cross (h : Local g p x S s) {d : ℕ} (hd₁ : s ≤ d) (hd₂ : d ≤ 2*s) {ht : 0 ≤ t}
    (hw : ordinary (ghost g S ht) 1 (some x) none w ≠ 0) :
    ∃ y u v, w = u ++ some y :: v ∧ (∀ i ∈ u, i ≠ none) ∧
      ‖p y‖ ≤ (d:ℝ) ∧ (d : ℝ) - 1 < ‖p y‖ := by
  let A := gate (fun j => p j ∈ box d)
  have ha : ¬ A (some x) := fun hx => h.outer (Cut.box_subset (show d ≤ 3*s by omega) hx)
  have hn : none ∈ w := List.mem_of_getLast? (ordinary_ends _ _ hw).2
  obtain ⟨u,j,v,rfl,hj,hu,_⟩ :=
    (Height.first_of_forall hn (show A none from trivial) (good := fun _ => True) (by simp)).split
  obtain ⟨i,hi,hij⟩ := ordinary_last_step (show some x ≠ j by rintro rfl; contradiction) hw
  have he : Entered (ghost g S ht) 1 A j 1 :=
    ⟨hj,⟨i,hu i hi,hij⟩,zero_le_one,le_rfl,fun _ _ => rfl⟩
  obtain ⟨y,rfl,hy⟩ := ghost_entrance g S ht (A := fun j => p j ∈ box d)
    (fun i hi => Cut.box_subset hd₁ (h.inner i hi)) he
  obtain ⟨k,hk,hky⟩ := hy.adjacent
  have hl := lt_of_not_ge (mt mem_box_norm.mpr hk)
  have hr := mem_box_norm.mp hy.inside
  have hd := norm_le_norm_sub_add (p k) (p y)
  rw [h.step _ _ hky (Cut.box_subset hd₂ hy.inside)] at hd
  refine ⟨y,u,v,rfl,?_,hr,by linarith only [hl,hd]⟩
  intro j hj hnone
  exact hu j hj (hnone.symm ▸ (show A none from trivial))

theorem Local.first (h : Local g p x S s) {ht : 0 ≤ t}
    (hw : ordinary (ghost g S ht) 1 (some x) none w ≠ 0) :
    ∃ y u v, w = u ++ some y :: v ∧ (∀ i ∈ u, i ≠ none) ∧
      ‖p y‖ ≤ 2*s ∧ (2 : ℝ)*s - 1 < ‖p y‖ := by
  simpa only [Nat.cast_mul,Nat.cast_two] using
    h.cross (d := 2*s) (by omega) le_rfl hw

theorem Local.cover (h : Local g p x S s) (hr : 1 ≤ r) (hs : (L+4)*r ≤ s)
    {ht : 0 ≤ t} (hw : ordinary (ghost g S ht) 1 (some x) none w ≠ 0) :
    ∃ f : Site → Site, Set.InjOn f (box r) ∧
      ∀ v ∈ box r, f v ∈ collar L s r ∧ Height.First (target p (f v) r) (· ≠ none) w := by
  obtain ⟨y,u,w,rfl,hy,h₁,h₂⟩ := h.first hw
  have ht : ((L:ℝ)+4)*r ≤ s := by exact_mod_cast hs
  have hu : (1:ℝ) ≤ r := by exact_mod_cast hr
  refine ⟨fun v => p y-v, fun _ _ _ _ he => sub_right_inj.mp he,fun v hv => ⟨?_,?_⟩⟩
  · have hv' := mem_box_norm.mp hv
    have hc : ‖p y-v‖ + 3*r ≤ 3*s := by
      linarith only [ht,h₁,hv',norm_sub_le (p y) v,
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (Nat.cast_nonneg (α:=ℝ) r)]
    refine Finset.mem_filter.mpr ⟨mem_box_norm.mpr ?_,hc,?_⟩
    · push_cast
      linarith only [hc,hu]
    · linarith only [ht,h₂,hv',norm_le_norm_sub_add (p y) v,hu]
  · refine prior_of_prefix ?_ hy
    change p y - (p y-v) ∈ box r
    rwa [sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
