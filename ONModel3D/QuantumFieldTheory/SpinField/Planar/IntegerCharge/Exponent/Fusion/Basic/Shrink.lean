module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup

/-! Each displacement can approach zero independently, including
across two concatenated lists of displacements. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology

theorem shrinking_iff {ι : Type*} {L : Filter ι} {m : ℕ} {h : ι → Config 2 m} :
    Tendsto h L (shrinking m) ↔
      (∀ j, Tendsto (fun i => h i j) L (𝓝 0)) ∧ ∀ᶠ i in L, ∀ j, h i j ≠ 0 := by
  rw [shrinking, tendsto_nhdsWithin_iff, tendsto_pi_nhds]
  rfl

instance shrinking_neBot (m : ℕ) : (shrinking m).NeBot := by
  have h : Tendsto (fun x : Point 2 => fun _ : Fin m => x) (𝓝[≠] 0) (shrinking m) := by
    refine shrinking_iff.mpr ⟨fun _ => tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
    exact (show ∀ᶠ x : Point 2 in 𝓝[≠] 0, x ≠ 0 from self_mem_nhdsWithin).mono fun _ hx _ => hx
  exact h.neBot

theorem shrinking_zero (m : ℕ) : Tendsto id (shrinking m) (𝓝 0) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

theorem shrinking_event (m : ℕ) : ∀ᶠ h in shrinking m, ∀ j, h j ≠ 0 :=
  self_mem_nhdsWithin

theorem shrinking_map (f : Point 2 → Point 2) (hf : Continuous f) (h0 : f 0 = 0)
    (hi : Function.Injective f) (m : ℕ) :
    Tendsto (fun h : Config 2 m => f ∘ h) (shrinking m) (shrinking m) := by
  refine shrinking_iff.mpr ⟨fun j => ?_, (shrinking_event m).mono fun h hh j he =>
    hh j (hi (he.trans h0.symm))⟩
  have ht := (shrinking_iff.mp (tendsto_id (x := shrinking m))).1 j
  simpa only [h0, Function.comp_def, id_eq] using (hf.tendsto 0).comp ht

theorem shrinking_append (n m : ℕ) :
    Tendsto (fun a : Config 2 n × Config 2 m => Fin.append a.1 a.2)
      ((shrinking n) ×ˢ (shrinking m)) (shrinking (n + m)) := by
  have hl := shrinking_iff.mp ((tendsto_fst : Tendsto Prod.fst
    ((shrinking n) ×ˢ (shrinking m)) (shrinking n)))
  have hr := shrinking_iff.mp ((tendsto_snd : Tendsto Prod.snd
    ((shrinking n) ×ˢ (shrinking m)) (shrinking m)))
  apply shrinking_iff.mpr
  constructor
  · simpa only [Fin.forall_fin_add, Fin.append_left, Fin.append_right] using And.intro hl.1 hr.1
  filter_upwards [hl.2, hr.2] with a ha hb
  simpa only [Fin.forall_fin_add, Fin.append_left, Fin.append_right] using And.intro ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
