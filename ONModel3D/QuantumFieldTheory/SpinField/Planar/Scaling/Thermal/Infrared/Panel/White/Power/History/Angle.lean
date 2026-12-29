module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Causal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment

/-! Separate the exact records belonging to the other parents
before revealing the current failure mark. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U) {z : t.Stops U} {S : Finset ↥(t.B U)} {i : ℕ} {p : Site × ℕ}

variable {a : ↥(t.B U)}

theorem exact_stop (ha : a ∈ t.selected ω) (hn : a ∉ S) (hz : (z a).val = i) :
    t.exactAt ω i S z =
      t.exactAt ω i (insert a S) z ∪ t.child (location t.r ω a) i := by
  have h₀ : a ∈ t.active ω i z := (t.mem_active ω).mpr ⟨ha,hz.ge⟩
  have h₁ : a ∉ t.active ω (i+1) z :=
    fun h => by have := ((t.mem_active ω).mp h).2; omega
  have hs : t.active ω i z \ S = insert a (t.active ω i z \ insert a S) := by
    ext c
    by_cases h : c = a <;> simp [h,h₀,hn]
  have hu : t.active ω (i+1) z ∩ insert a S = t.active ω (i+1) z ∩ S := by
    ext c
    by_cases h : c = a <;> simp [h,h₁]
  rw [exactAt,exactAt,hs,biUnion_insert,hu]
  ac_rfl

theorem active_next (z : t.Stops U) (ha : a ∈ t.selected ω)
    {l : t.StopIndex} (hl : i < l.val) :
    t.active ω (i+1) (Function.update z a l) = insert a (t.active ω (i+1) z) := by
  ext c
  by_cases h : c = a
  · subst c
    simp [t.mem_active,ha,show i+1 ≤ l.val from hl]
  simp only [mem_insert,t.mem_active,h,Function.update_of_ne h,false_or]

theorem active_update (hz : i ≤ (z a).val) {l : t.StopIndex} (hl : i ≤ l.val) :
    t.active ω i (Function.update z a l) = t.active ω i z := by
  rw [active,active,t.alive_update z a hz hl i le_rfl]

theorem exact_continue (S : Finset ↥(t.B U)) (ha : a ∈ t.selected ω) (hz : (z a).val = i)
    {l : t.StopIndex} (hl : i < l.val) :
    t.exactAt ω i (insert a S) (Function.update z a l) =
      t.exactAt ω i (insert a S) z ∪ t.parent (location t.r ω a) i := by
  have he : insert a (t.active ω (i+1) z) ∩ insert a S =
      insert a (t.active ω (i+1) z ∩ insert a S) := by
    ext c
    by_cases h : c = a <;> simp [h]
  rw [exactAt,exactAt,t.active_update ω hz.ge hl.le,t.active_next ω z ha hl,
    he,biUnion_insert]
  ac_rfl

theorem exact_disjoint (S : Finset ↥(t.B U)) (hi : i < t.f) (hs : z ∈ t.safe ω i)
    (ha : a ∈ t.selected ω) (hz : (z a).val = i) :
    Disjoint (t.exactAt ω i (insert a S) z) (t.parent (location t.r ω a) i) := by
  have ha' : a ∈ t.active ω i z := (t.mem_active ω).mpr ⟨ha,hz.ge⟩
  have hd {c} (hc : c ∈ t.active ω i z) (hne : c ≠ a) :
      Disjoint (t.parent (location t.r ω c) i) (t.parent (location t.r ω a) i) :=
    t.parent_disjoint i (hs i le_rfl c hc a ha' hne)
  apply disjoint_left.mpr
  intro x hx hx'
  rcases mem_union.mp hx with h | h
  · obtain ⟨c,hc,he⟩ := mem_biUnion.mp h
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    have hca : c ≠ a := fun hca => hn (mem_insert.mpr (.inl hca))
    have h₁ := t.outer_neighborhood hi ω (t.active_selected ω i z hc)
    exact disjoint_left.mp (hd hc hca)
      (h₁ (subset_neighborhood _ (t.child_subset_outer _ i he))) hx'
  · obtain ⟨c,hc,he⟩ := mem_biUnion.mp h
    have hn := (mem_inter.mp hc).1
    have hca : c ≠ a := by
      rintro rfl
      have := ((t.mem_active ω).mp hn).2
      omega
    exact disjoint_left.mp (hd (t.active_mono ω (Nat.le_succ i) hn) hca) he hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
