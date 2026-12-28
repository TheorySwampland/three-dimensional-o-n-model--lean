module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Estimate

/-! A single growing observation region contains all test positions
used in each of the local Ward experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Experiment

open Critical Filter QFTInfra.Foundation
open Collision (State)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {ν : State} (e : Experiment ν) (S : LatticeFamily) (p : RealTest)

def Exhausts : Prop :=
  ∀ D : ℝ, ∀ᶠ s in atTop, ∀ᶠ j in atTop, ∀ x : Site,
    ‖latticePoint (mesh j).val x‖ ≤ D → x ∈ (e.sensor s j).sites

/-- Both errors can be bounded on a word-specific ray. -/
def Bounds (w : Word) : Prop :=
  ∃ (i : Fin 3) (R : ℕ → ℕ → ℕ),
    Tendsto (Function.uncurry (e.price S p w i R)) (atTop.curry atTop) (𝓝 0) ∧
    Mirror.Reads e.mirror (e.traceMoment S p w i R)

variable {e S p} {w : Word}

theorem Exhausts.inside (h : e.Exhausts)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) :
    ∀ᶠ s in atTop, ∀ᶠ j in atTop, Source.Encloses (mesh j) w (e.sensor s j) := by
  have hk : IsCompact (⋃ i, tsupport ⇑(w.test i)) := isCompact_iUnion hc
  obtain ⟨D, hD⟩ := hk.isBounded.exists_norm_le
  filter_upwards [h D] with s hs
  filter_upwards [hs] with j hj
  exact fun i x hx he => hx (hj x (hD _ (Set.mem_iUnion.mpr ⟨i, he⟩)))

theorem Bounds.checks (h : e.Bounds S p w) (hS : IsRawField S) (he : e.Exhausts)
    (hc : ∀ i, HasCompactSupport ⇑(w.test i)) : e.Checks S p w := by
  obtain ⟨i, R, hs, hm⟩ := h
  exact Estimate.checks (i := i) (R := R) ⟨he.inside hc, hs, hm⟩ hS

theorem Exhausts.covers (h : e.Exhausts) (hS : IsRawField S) (hp : HasCompactSupport ⇑p)
    (h₁ : e.Bounds S p (Word.probe p))
    (h₂ : ∀ n : ℕ, 4 ≤ n → Even n → ∀ l : Fin n → Fin 2,
      ∃ (x : Config 2 n) (U : Set (Config 2 n)),
        Function.Injective x ∧ U ∈ 𝓝 x ∧
        ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
          FirstZero.Ball.Separate f →
          (∀ y : Config 2 n, (∀ i, y i ∈ tsupport ⇑(f i)) → y ∈ U) →
          e.Bounds S p (Word.time l f)) :
    e.Covers S p := by
  refine ⟨h₁.checks hS h (fun _ => hp), fun n hn he l => ?_⟩
  obtain ⟨x, U, hx, hU, hf⟩ := h₂ n hn he l
  exact ⟨x, U, hx, hU, fun f hc hd hu => (hf f hc hd hu).checks hS h hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Experiment
end
