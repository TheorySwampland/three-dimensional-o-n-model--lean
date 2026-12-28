module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action

/-!
# Successive limits of strictly positive widths

Index zero is the outermost shell. Its width tends to zero first,
while the remaining widths are held fixed. A bound on an earlier
width may depend on every width that is still fixed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

def successive : (k : ℕ) → Filter (Fin k → ℝ)
  | 0 => pure (fun _ => 0)
  | k+1 => (successive k).bind fun w =>
      (𝓝[>] (0:ℝ)).map (fun t => (Fin.cons t w : Fin (k+1) → ℝ))

theorem eventually_step {k : ℕ} {P : (Fin (k+1) → ℝ) → Prop} :
    (∀ᶠ w in successive (k+1), P w) ↔
      ∀ᶠ w in successive k, ∀ᶠ t : ℝ in 𝓝[>] 0, P (Fin.cons t w) := by
  simp only [successive, eventually_bind, eventually_map]

instance successive_neBot (k : ℕ) : (successive k).NeBot := by
  induction k with
  | zero => rw [successive]; infer_instance
  | succ k ih =>
    refine forall_mem_nonempty_iff_neBot.mp fun s hs => ?_
    have he : ∀ᶠ w in successive (k+1), w ∈ s := hs
    obtain ⟨w,hw⟩ := (eventually_step.mp he).exists
    obtain ⟨t,ht⟩ := hw.exists
    exact ⟨_,ht⟩

theorem small_width {k : ℕ} {r : Fin k → ℝ} (hr : ∀ j, 0 < r j) :
    ∀ᶠ w in successive k, ∀ j, w j ∈ Set.Ioo 0 (r j) := by
  induction k with
  | zero => exact Eventually.of_forall fun _ j => j.elim0
  | succ k ih =>
    apply eventually_step.mpr
    filter_upwards [ih (r := fun j => r j.succ) (fun j => hr _)] with w hw
    filter_upwards [Ioo_mem_nhdsGT (hr 0)] with t ht j
    cases j using Fin.cases with
    | zero => exact ht
    | succ j => simpa only [Fin.cons_succ] using hw j

/-- Insert a contraction at the outer shell. No bound uniform in the
inner positive widths is needed for this limit. -/
theorem tendsto_step {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : (Fin (k+1) → ℝ) → α} {g : (Fin k → ℝ) → α} {a : α}
    (hg : Tendsto g (successive k) (𝓝 a))
    (hf : ∀ᶠ w in successive k,
      Tendsto (fun t => f (Fin.cons t w)) (𝓝[>] (0:ℝ)) (𝓝 (g w))) :
    Tendsto f (successive (k+1)) (𝓝 a) := by
  refine tendsto_def.mpr fun s hs => ?_
  obtain ⟨U,hUs,hU,ha⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ w in successive (k+1), f w ∈ s
  apply eventually_step.mpr
  filter_upwards [hf,hg.eventually (hU.eventually_mem ha)] with w hw hw'
  exact (hw.eventually (hU.eventually_mem hw')).mono fun _ h => hUs h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
