module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! Charge neutrality, reality and symmetry within each sign for labeled
magnetic moments. Both the window and the normalization may depend on
the label, including in limits of labeled tables. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter Stable
open scoped Topology

variable {I J : Type} {F : Stable.Data I}

theorem Stable.Symmetric.pull (h : Stable.Symmetric F) (f : J → I) :
    Stable.Symmetric (fun p n => F (p.map f) (n.map f)) where
  perm hp hn := h.perm (hp.map f) (hn.map f)
  neutral p n he := h.neutral _ _ (by simpa only [List.length_map] using he)
  real p n := h.real _ _

theorem Stable.Symmetric.scale (h : Stable.Symmetric F) (r s : I → ℝ) :
    Stable.Symmetric (scaled F r s) where
  perm hp hn := by rw [scaled, scaled, (hp.map r).prod_eq, (hn.map s).prod_eq, h.perm hp hn]
  neutral p n he := by rw [scaled, h.neutral p n he, mul_zero]
  real p n := by rw [scaled, h.real p n]; simp

theorem Stable.Symmetric.of_tendsto {α : Type*} {L : Filter α} [L.NeBot]
    {A : α → Stable.Data I} (h : ∀ᶠ i in L, Stable.Symmetric (A i))
    (ht : ∀ p n, Tendsto (fun i => A i p n) L (𝓝 (F p n))) : Stable.Symmetric F where
  perm hp hn := tendsto_nhds_unique_of_eventuallyEq (ht _ _) (ht _ _)
    (h.mono fun _ hi => hi.perm hp hn)
  neutral p n he := tendsto_nhds_unique_of_eventuallyEq (ht p n) tendsto_const_nhds
    (h.mono fun _ hi => hi.neutral p n he)
  real p n := tendsto_nhds_unique_of_eventuallyEq (ht p n)
    (((Complex.continuous_ofReal.comp Complex.continuous_re).tendsto _).comp (ht p n))
    (h.mono fun _ hi => hi.real p n)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

/-- Reorderings, vanishing of unbalanced words and reality persist
under arbitrary real normalization of each signed label. -/
theorem Input.symmetric_labels (h : Input ν S z μ Δ) (f : I → RealTest)
    (hf : ∀ i, Window (f i)) (r s : I → ℝ) :
    Stable.Symmetric (scaled (fun p n => moment μ (p.map f) (n.map f)) r s) := by
  have hg (p : List I) : Windows (p.map f) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact hf i
  apply Stable.Symmetric.scale
  constructor
  · intro p p' n n' hp hn
    exact (moment_perm_left μ (hp.map f) _).trans (moment_perm_right μ (hn.map f) _)
  · intro p n he
    exact h.moment_unbalanced (hg p) (hg n) (by simpa only [List.length_map] using he)
  · exact fun p n => h.moment_real (hg p) (hg n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
