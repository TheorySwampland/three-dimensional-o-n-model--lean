module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Weighted

/-! Tests of the visited set in a partially depleted region.
A visit is recorded exactly when the terminal radius is below
the initial one, including at initially weakened sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open MeasureTheory
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open Equator.Window.Bridge
open scoped ENNReal Classical

variable {Λ : Finset Site}
local notation "G" => freeGraph betaChi_pos.le Λ

def seen (q r : ↥Λ → ℝ) := Mesh.visited (fun x => 1 + (r x - q x))

theorem mem_seen (q r : ↥Λ → ℝ) (x : ↥Λ) : x ∈ seen q r ↔ r x < q x := by
  simp [seen]

def event (q : ↥Λ → ℝ) (E : Set (Finset ↥Λ)) : Set (↥Λ → ℝ) :=
  {r | seen q r ∈ E}

theorem measurable_event (q : ↥Λ → ℝ) (E : Set (Finset ↥Λ)) :
    MeasurableSet (event q E) :=
  (Mesh.measurable_visited E).preimage (show Measurable
    (fun r : ↥Λ → ℝ => fun x => 1 + (r x - q x)) from
      Measurable.of_eval fun x => measurable_const.add
        ((measurable_pi_apply x).sub measurable_const))

def sample (q : ↥Λ → ℝ) (a b : ↥Λ) (E : Set (Finset ↥Λ)) : ℝ≥0∞ :=
  tested G q a b (fun w => if w.toFinset ∈ E then 1 else 0)

def probe (a b : ↥Λ) (E : Set (Finset ↥Λ)) : Kernel ↥Λ :=
  fun w => if w.toFinset ∈ E then bare G a b w else 0

theorem probe_act (q : ↥Λ → ℝ) (a b : ↥Λ) (E : Set (Finset ↥Λ)) :
    act (probe a b E) (Z G) q = Z G q * sample q a b E := by
  rw [sample,tested,← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [probe]
  split <;> simp [bare_vacuum]

theorem probe_law (q : ↥Λ → ℝ) (a b : ↥Λ) (E : Set (Finset ↥Λ))
    {F : Reading ↥Λ} (hf : Measurable F) :
    act (probe a b E) (Z G * F) q =
      Z G q * ∫⁻ h, (event q E).indicator F (h 0) ∂Marked.law G q a b := by
  have hm := hf.indicator (measurable_event q E)
  rw [← Marked.law_total _ _ _ _ hm,← bare_act _ hm]
  refine tsum_congr fun w => ?_
  have he : ∀ r : ↥Λ → ℝ, (∀ i, r i < q i ↔ i ∈ w) →
      (r ∈ event q E ↔ w.toFinset ∈ E) := by
    intro r hr
    have hw : seen q r = w.toFinset := by
      ext i
      rw [mem_seen,List.mem_toFinset]
      exact hr i
    change seen q r ∈ E ↔ _
    rw [hw]
  have hs := (measurable_Z G).mul hf
  rw [probe]
  split
  · rename_i hw
    refine congrArg (_ * ·) (Mesh.integrate_support w q fun r _ hr => ?_)
    rw [Pi.mul_apply,Pi.mul_apply,Set.indicator_of_mem ((he r hr).mpr hw)]
  rename_i hw
  rw [zero_mul]
  have hz : integrate w (Z G * (event q E).indicator F) q =
      integrate w (fun r => 0 * (Z G * F) r) q := by
    refine Mesh.integrate_support w q fun r _ hr => ?_
    rw [Pi.mul_apply,Set.indicator_of_notMem (mt (he r hr).mp hw),mul_zero,zero_mul]
  rw [hz,integrate_smul _ hs,zero_mul,mul_zero]

theorem sample_law (q : ↥Λ → ℝ) (a b : ↥Λ) (E : Set (Finset ↥Λ)) :
    sample q a b E = Marked.law G q a b {h | h 0 ∈ event q E} := by
  have he := probe_law q a b E (F := 1) measurable_const
  rw [mul_one,probe_act] at he
  have hm : MeasurableSet {h : History ↥Λ | h 0 ∈ event q E} :=
    (measurable_event q E).preimage (measurable_pi_apply 0)
  apply (ENNReal.mul_right_inj (Z_pos G q).ne' (Z_top G q)).mp
  rw [he,← setLIntegral_one,← lintegral_indicator hm]
  rfl

theorem mass_eq (z : ℤ) (r : ℕ) (a b : ↥Λ) :
    mass z r a b = sample 1 a b {s | ∀ i ∈ s, ∀ j ∈ s,
      i.val 0 = z → j.val 0 = z → i.val - j.val ∈ box r} := by
  refine tsum_congr fun w => ?_
  dsimp only
  split_ifs with h₁ h₂ h₂
  · rw [one_mul]
  · exact (h₂ (by simpa only [Set.mem_ofPred_eq,List.mem_toFinset] using
      (show ∀ i ∈ w, ∀ j ∈ w, i.val 0 = z → j.val 0 = z → i.val - j.val ∈ box r from h₁))).elim
  · exact (h₁ (by simpa only [Set.mem_ofPred_eq,List.mem_toFinset,narrow] using h₂)).elim
  rw [zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
