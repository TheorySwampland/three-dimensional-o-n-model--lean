module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Top.Edge.Limit

/-! Label the two signs by arbitrary families of nonnegative compact
windows. Both families can use the same label set without requiring
that its two occurrences represent the same test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical
open Removal (mark mark_map)

variable {I : Type} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem Stable.scaled_one (F : Stable.Data I) : Stable.scaled F 1 1 = F := by
  funext p n
  simp only [Stable.scaled,Pi.one_def,List.map_const',List.prod_replicate,one_pow,
    mul_one,Complex.ofReal_one,one_mul]

private theorem windows_map {f : I → RealTest} (hf : ∀ i, Window (f i)) (p : List I) :
    Windows (p.map f) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact hf i

/-- The table indexed by all nonnegative compact windows. -/
theorem Input.window_result (h : Input ν S z μ Δ) :
    Stable.Result (fun p n : List {f // Window f} => moment μ (p.map Subtype.val) (n.map Subtype.val)) where
  symmetric := by
    simpa only [Stable.scaled_one] using
      h.symmetric_labels (fun f : {f // Window f} => f.val) (fun f => f.property) 1 1
  halfPlane := h.halfPlane.pull Subtype.val (fun f _ => f.property)
  edge a b p n := Top.Edge.pull Subtype.val (h.edge a.property b.property
    (windows_map (fun x => x.property) p) (windows_map (fun x => x.property) n))
  nonneg p n := h.moment_nonneg
    (windows_map (fun x => x.property) p) (windows_map (fun x => x.property) n)
  vacuum := by simp [moment]
  remove a p n := by
    have he := h.moment_remove a.property (windows_map (fun x => x.property) p)
      (windows_map (fun x => x.property) n)
    change _ ≤ mark (fun b m => (moment μ [a.val] [b]).re *
      (moment μ (p.map Subtype.val) m).re) (n.map Subtype.val) at he
    rw [mark_map] at he
    exact he

theorem Input.result_pair (h : Input ν S z μ Δ) (f g : I → RealTest)
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i)) :
    Stable.Result (fun p n => moment μ (p.map f) (n.map g)) := by
  simpa only [List.map_map,Function.comp_def] using h.window_result.pullPair
    (fun i => ⟨f i,hf i⟩) (fun i => ⟨g i,hg i⟩)

/-- Independent units for the two signs. The units can vanish, e.g.
to suppress the unused sign at a label. -/
theorem Input.result_labels (h : Input ν S z μ Δ) (f g : I → RealTest)
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i))
    (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Stable.Result (Stable.scaled (fun p n => moment μ (p.map f) (n.map g)) r s) :=
  (h.result_pair f g hf hg).scale r s hr hs

theorem Input.symmetric_pair_labels (h : Input ν S z μ Δ) (f g : I → RealTest)
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i)) (r s : I → ℝ) :
    Stable.Symmetric (Stable.scaled (fun p n => moment μ (p.map f) (n.map g)) r s) :=
  (h.result_pair f g hf hg).symmetric.scale r s

theorem Input.halfPlane_pair_labels (h : Input ν S z μ Δ) (f g : I → RealTest)
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i))
    (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Stable.HalfPlane (fun _ => True) (Stable.scaled (fun p n => moment μ (p.map f) (n.map g)) r s) :=
  (h.result_labels f g hf hg r s hr hs).halfPlane

theorem Input.edge_pair_labels (h : Input ν S z μ Δ) (f g : I → RealTest)
    (hf : ∀ i, Window (f i)) (hg : ∀ i, Window (g i))
    (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (a b : I) (p n : List I) :
    Top.Edge (Stable.scaled (fun p n => moment μ (p.map f) (n.map g)) r s) a b p n :=
  (h.result_labels f g hf hg r s hr hs).edge a b p n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
