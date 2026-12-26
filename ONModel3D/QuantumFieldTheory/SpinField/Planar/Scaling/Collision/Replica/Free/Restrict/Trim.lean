module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Plan

/-! Trimming a word never adds a site or changes its sheet. A volume
containing all the labels therefore preserves its load exactly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

variable {Λ : Finset Site} {p n : Legs}

theorem field_nonpos (Λ : Finset Site) {v : Dose} (hv : v ≤ 0) : field Λ v ≤ 0 :=
  fun i => hv i.val

theorem trim_length (Λ : Finset Site) (p : Legs) : (trim Λ p).length ≤ p.length :=
  List.length_filterMap_le _ _

theorem Inside.trim_length (hp : Inside Λ p) : (trim Λ p).length = p.length := by
  simpa only [cast, List.length_map] using congrArg List.length (cast_trim hp)

theorem trim_mem {x : Bool × ↥Λ} (hx : x ∈ trim Λ p) : (x.1, x.2.val) ∈ p := by
  obtain ⟨y, hy, he⟩ := List.mem_filterMap.mp hx
  split at he
  · cases Option.some.inj he
    exact hy
  · contradiction

theorem allowed_restrict {v : Dose} {S : Site → Site → Prop} (h : Chain.Allowed v S p n)
    (Λ : Finset Site) : Chain.Allowed (field Λ v) (fun i j => S i.val j.val)
      (trim Λ p) (trim Λ n) where
  plain _ hx _ hy hxy := h.plain _ (trim_mem hx) _ (trim_mem hy) hxy
  source _ hx j hj := h.source _ (trim_mem hx) j.val hj
  target _ hy i hi := h.target _ (trim_mem hy) i.val hi

theorem load_cast (a b : Site → ℝ) (p n : List (Bool × ↥Λ)) :
    Probe.load (a ∘ Subtype.val) (b ∘ Subtype.val) p n =
      Probe.load a b (cast Λ p) (cast Λ n) := by
  simp only [Probe.load, cast, List.map_map, Function.comp_def]

theorem load_trim (a b : Site → ℝ) (hp : Inside Λ p) (hn : Inside Λ n) :
    Probe.load (a ∘ Subtype.val) (b ∘ Subtype.val) (trim Λ p) (trim Λ n) =
      Probe.load a b p n := by
  rw [load_cast, cast_trim hp, cast_trim hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
