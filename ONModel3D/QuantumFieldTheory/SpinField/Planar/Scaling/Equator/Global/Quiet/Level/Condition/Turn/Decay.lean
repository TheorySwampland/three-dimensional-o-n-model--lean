module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Turn.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Chain.Decay

/-! Decoupling for a field on an arbitrary finite volume. The extra
site used in the proof need not be a site of the original volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Prior.Sheet (Thin cube_mono)
open Block (energy Wing Suppressed)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ} {Λ : Finset Site}

structure Weak (f : ↥Λ → ℝ) (m : ℝ) (R : ℕ) (c : Site) : Prop where
  room : move c (box (40*R)) ⊆ Λ
  bound : ∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → f i ≤ m

theorem decay (hμ : IsFreeBoundaryState betaChi μ) (hB : 0 ≤ B) (p k : ℕ) :
    ∃ d : ℕ, ∀ᶠ L : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {f : ↥Λ → ℝ} {m : ℝ} {N : ℕ} {a b : Site} {P S Q : Finset Site},
      (L^(p+k+2))^2*R ≤ N → (N:ℝ) ≤ 2*(L^(p+k+2))^2*R → 0 ≤ f → 0 ≤ m → energy μ m N ≤ L^p →
      P ⊆ move a (box N) → Q ⊆ move b (box N) → S ∪ P ∪ Q ⊆ Λ →
      (∀ J ⊆ S ∪ P ∪ Q, Thin J B) → (∀ c ∈ P ∪ Q, Weak f m R c) →
      (∀ c ∈ P, ∀ y ∈ Q, 12*(R:ℝ)+1 < dist c y) →
      (∀ c ∈ P, ∀ y ∈ Q, Suppressed f R c y (1 / L^d)) →
      Equator.Prior.cmi (ensemble (tilted f)) S P Q ≤ 1 / L^k := by
  obtain ⟨d,h⟩ := Chain.decay hμ hB p k
  refine ⟨d,?_⟩
  filter_upwards [h] with L hL
  filter_upwards [hL] with R hr
  intro Λ f m N a b P S Q h₁ h₂ hf hm hE hp hq hs hh hW hcy hT
  obtain ⟨Ω,o,g,hΛ,ho,hi,hg,he,hl⟩ := extend hf
  have hw (c : Site) (hc : c ∈ P ∪ Q) : Wing o g m R c := by
    have h := hW c hc
    refine ⟨fun hu => ho (h.room hu),fun i hu => ?_,h.room.trans hΛ⟩
    exact (he _ (h.room hu)).trans_le (h.bound _ hu)
  have hw' (c : Site) (hc : c ∈ P ∪ Q) : move c (box (4*R)) ⊆ Λ :=
    (cube_mono (by omega)).trans (hW c hc).room
  rw [← hl]
  refine hr h₁ h₂ hi hg hm hE hp hq (hs.trans hΛ) hh
    (fun _ h => hw _ (mem_union_left _ h)) (fun _ h => hw _ (mem_union_right _ h))
    hcy fun c hc y hy i j hx hz => ?_
  exact (transverse_eq hl i j (hw' _ (mem_union_left _ hc) hx)
    (hw' _ (mem_union_right _ hy) hz)).trans_le (hT c hc y hy _ _ hx hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Turn
end
