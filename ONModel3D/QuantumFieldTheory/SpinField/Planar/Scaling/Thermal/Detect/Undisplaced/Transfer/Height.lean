module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.LongMean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.HeightChange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Large

/-! Far changes average out over the private heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {ω : Sample} {k : Nets.Label} {n : ℕ} {E : ℝ}

theorem long_mean (hν : Row β ν) (hc : N.Comparable)
    (hn : n = 2 ∨ n = 3) (h : N.MeanLong W ν r ω k E) :
    ∃ g : Height.Label → ℝ, Integrable g Height.law.toMeasure ∧
      (∫ η, g η ∂Height.law.toMeasure) ≤ tuplePrice N.k W * N.depth k.1 ^ 21 * Real.sqrt E ∧
      ∀ η, 0 ≤ g η ∧
        let z := replaceHeight (!k.1) ω η
        Chain.LongChange (N.largeTable W ν r z k) (N.patchTable W ν r z k)
          (N.oldEntry z k) ν (N.depth k.1) n (g η) := by
  let s := (N.largeTable W ν r ω k).root
  let t := (N.patchTable W ν r ω k).root
  have hℓ := (Nets.layer_regular N) W r ω k (!k.1) (N.enlarged ω k) s hν hc
  obtain ⟨g, hg, hu, hv⟩ := (h n hn s t).uniform
    (N.layer_plan W ν r ω k (!k.1) (N.enlarged ω k) s (N.depth k.1))
    (N.layer_plan W ν r ω k (!k.1) (N.patch ω k) t (N.depth k.1))
    (rate_pos W N.k) (budget_one W N.k) (fun η => (hℓ η).signal ν (Or.inl rfl))
    (fun η => (hℓ η).velocity) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  exact ⟨g, hg, hu.trans (N.long_aggregate W hc hn E), fun η =>
    ⟨(hv η).1, N.refreshed_long W ν r s t η (hv η).2⟩⟩

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {ω : Sample} {k : Nets.Label} {E H : ℝ}

private theorem change_mono {I J : Type} [Fintype I] [Fintype J] {T : Grid.Table I}
    {U : Grid.Table J} {e : J ↪ I} {M : ℝ} {n : ℕ}
    (h : Chain.LongChange T U e ν M n E) (hle : E ≤ H) :
    Chain.LongChange T U e ν M n H :=
  ⟨fun i hi hd hu b => (h.added i hi hd hu b).trans hle,
    fun j hj hd b => (h.retained j hj hd b).trans hle⟩

theorem patch_long (hν : Row β ν) (hc : N.Comparable)
    (h : N.MeanLong W ν r ω k E) :
    ∃ g : Height.Label → ℝ, Integrable g Height.law.toMeasure ∧
      (∫ η, g η ∂Height.law.toMeasure) ≤
        2 * (tuplePrice N.k W * N.depth k.1 ^ 21 * Real.sqrt E) ∧
      ∀ η, 0 ≤ g η ∧ N.PatchLong W ν r (replaceHeight (!k.1) ω η) k (g η) := by
  obtain ⟨f, hi, hp, h₂⟩ := (Nets.long_mean N) W hν hc (n := 2) (Or.inl rfl) h
  obtain ⟨g, hj, hq, h₃⟩ := (Nets.long_mean N) W hν hc (n := 3) (Or.inr rfl) h
  refine ⟨f + g, hi.add hj, ?_, fun η => ⟨add_nonneg (h₂ η).1 (h₃ η).1, ?_⟩⟩
  · rw [integral_add' hi hj, two_mul]
    exact add_le_add hp hq
  rintro n (rfl | rfl)
  · exact change_mono (h₂ η).2 (le_add_of_nonneg_right (h₃ η).1)
  exact change_mono (h₃ η).2 (le_add_of_nonneg_left (h₂ η).1)

theorem height_change (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (h : N.MeanLong W ν r ω k E)
    (ht : ∀ η, let z := replaceHeight (!k.1) ω η
      Chain.MotionBound (N.largeTable W ν r z k) ν p H ∧
      Chain.MotionBound (N.patchTable W ν r z k) ν p H) :
    N.HeightChange W ν p r ω k
      (2 * H + correctionPrice N.k W * N.depth k.1 ^ 33 * Real.sqrt E) := by
  obtain ⟨g, hg, hle, hb⟩ := (Nets.patch_long N) W hν hc h
  let C := longPrice N.k * N.depth k.1 ^ 12
  have hC : 0 ≤ C := mul_nonneg (longPrice_pos _).le (by positivity)
  refine ⟨fun η => H + H + C * g η, (integrable_const _).add (hg.const_mul C), ?_,
    .of_forall fun η => ?_⟩
  · rw [integral_add (integrable_const _) (hg.const_mul C), integral_const, probReal_univ,
      one_smul, integral_const_mul]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hC)).trans_eq ?_
    unfold C correctionPrice
    ring
  exact (Nets.signed_change N) W hν hc r p (hb η).1 (hb η).2 (ht η).1 (ht η).2

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
