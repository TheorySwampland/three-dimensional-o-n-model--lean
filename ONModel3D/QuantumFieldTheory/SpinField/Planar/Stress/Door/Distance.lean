module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Rim
import Mathlib.Tactic.Linarith

/-! Locality bookkeeping for a prediction and distant spectators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

def Far (s : ℕ) (x : Site) (F : Observable) : Prop :=
  Continuous F ∧ ∃ B : Finset Site, DependsOn F (B : Set Site) ∧
    ∀ y ∈ B, 8 * (s : ℝ) ≤ ‖y - x‖

def Near (s : ℕ) (x : Site) (F : Observable) : Prop :=
  Continuous F ∧ ∃ B : Finset Site, DependsOn F (B : Set Site) ∧
    ∀ y ∈ B, ‖y - x‖ ≤ 5 * (s : ℝ)

variable {s : ℕ} {x y : Site} {F H : Observable}

theorem Far.mul (hf : Far s x F) (hh : Far s x H) :
    Far s x (fun σ => F σ * H σ) := by
  obtain ⟨hf, A, ha, ha'⟩ := hf
  obtain ⟨hh, B, hb, hb'⟩ := hh
  refine ⟨hf.fun_mul hh, A ∪ B, ?_, fun u hu => (Finset.mem_union.mp hu).elim (ha' _) (hb' _)⟩
  intro σ τ h
  exact congrArg₂ (· * ·) (ha (fun i hi => h i (Finset.mem_union_left _ hi)))
    (hb (fun i hi => h i (Finset.mem_union_right _ hi)))

theorem Far.prod {ι : Type} {f : ι → Observable} {t : Finset ι}
    (h : ∀ i ∈ t, Far s x (f i)) : Far s x (fun σ => ∏ i ∈ t, f i σ) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨by simp only [Finset.prod_empty]; exact continuous_const, ∅, fun _ _ _ => by simp, by simp⟩
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Far.abs (h : Far s x F) : Far s x (fun σ => |F σ|) := by
  obtain ⟨hc, A, ha, hu⟩ := h
  exact ⟨hc.abs, A, fun _ _ he => congrArg (fun t : ℝ => |t|) (ha he), hu⟩

theorem Far.outside (h : Far s x F) (hs : 1 ≤ s) :
    DependsOn F {u | u - x ∉ box (s - 1)} := by
  obtain ⟨_, A, ha, hu⟩ := h
  apply ha.mono
  intro u hi h
  have h₁ := Critical.mem_box_norm.mp h
  have h₂ : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  linarith [hu u hi]

theorem Near.far (h : Near s y F) (he : 32 * (s : ℝ) ≤ ‖y - x‖) : Far s x F := by
  obtain ⟨hc, A, ha, hu⟩ := h
  refine ⟨hc, A, ha, fun u hi => ?_⟩
  have h₁ := norm_sub_le_norm_sub_add_norm_sub y u x
  rw [norm_sub_rev y u] at h₁
  linarith [hu _ hi, Nat.cast_nonneg (α := ℝ) s]

theorem near_shift (x : Site) (hf : Continuous F) (ha : DependsOn F (box s : Set Site)) :
    Near s x (fun σ => F (shift x σ)) := by
  refine ⟨hf.comp (continuous_shift x), (box s).image (fun u => x + u), ?_, ?_⟩
  · intro σ τ he
    exact ha fun i hi => he _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    rw [add_sub_cancel_left]
    linarith [Critical.mem_box_norm.mp hu, Nat.cast_nonneg (α := ℝ) s]

theorem Far.center (h : Far s x H) : Far s 0 (fun σ => H (shift (-x) σ)) := by
  obtain ⟨hh, B, hb, hu⟩ := h
  refine ⟨hh.comp (continuous_shift _), B.image (fun u => -x + u), ?_, ?_⟩
  · intro σ τ he
    exact hb fun i hi => he _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · intro y hy
    obtain ⟨u, hi, rfl⟩ := Finset.mem_image.mp hy
    rw [sub_zero, ← sub_eq_neg_add]
    exact hu u hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
