module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Sharp

/-! Reduction to a full set at a single order in the mixed induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Forest Prediction Finset MeasureTheory Stress.Fixed
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (map_block)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k : ℕ} {a H : ℝ}

def Full (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K k : ℕ) (a H : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I = K →
    ∀ (x : I → LatticeBond) (q : I → Prop) [DecidablePred q] (flag : Bool)
      (j : Fin 2) (z : I) (m : ℕ), k ≤ m →
      (∀ i u, (k : ℝ) * gap (x i) (x u) ≤ m) →
        ∃ t : Cumulant.Tree I, t.Fits univ ∧
          prediction (body ν T M R K x q flag j univ z) m ≤
            H * t.product R a x univ * price ν R m (legs q flag univ)

theorem extend_order (h : Sharp ν T M R K k a H) (hf : Full ν T M R (K+1) k a H) :
    Sharp ν T M R (K+1) k a H := by
  intro I _ _ x q _ flag j A hA z hz m hm hd
  by_cases hl : A.card ≤ K
  · obtain ⟨t,ht,hp⟩ := h x q flag j A hl z hz m hm hd
    refine ⟨t,ht,?_⟩
    unfold body
    rw [cluster_cut hA hl]
    exact hp
  have hcard : Fintype.card ↥A = K+1 := by rw [Fintype.card_coe]; omega
  have : Nonempty ↥A := ⟨⟨z,hz⟩⟩
  let e : ↥A ↪ I := Function.Embedding.subtype _
  let y : ↥A := ⟨z,hz⟩
  have he : univ.map e = A := map_block A
  let P := fun w => prediction (body ν T M R (K+1) x q flag j A z) m ≤
    H * w * price ν R m (legs q flag A)
  have ht := Induction.tree_map e x univ R a P
  rw [he] at ht
  refine ht.mpr ?_
  obtain ⟨t,ht',hp⟩ := hf hcard (x ∘ e) (fun i => q (e i)) flag j y m hm
    (fun i u => hd _ i.property _ u.property)
  refine ⟨t,ht',?_⟩
  have h₁ := body_map ν T M R (K+1) x q flag j e univ y
  have h₂ := legs_map q flag e univ
  rw [he] at h₁ h₂
  unfold P
  rw [← h₁,← h₂] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
