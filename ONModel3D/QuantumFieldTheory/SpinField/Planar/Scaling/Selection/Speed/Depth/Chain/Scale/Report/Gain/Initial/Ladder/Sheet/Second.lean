module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Toggle

/-! A tile can use either of two height partitions. In the combined
partition the unused height variables are independent uniform draws
attached to empty cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory
open scoped Classical

variable {I J H G : Type} {q L : ℕ} {d K : ℝ} {c : Site}
    (A : Second H I q d K c L) (S : Set Site) (B : Second G J q d K c L)

def Second.choice : Second (H ⊕ G) (I ⊕ J) q d K c L where
  zone := toggle S A.zone B.zone
  label i := Sum.elim (A.label i) (B.label i)
  cell := toggle S A.cell B.cell
  parent i := Sum.map (A.parent i) (B.parent i)
  factor i := Sum.elim (A.factor i) (B.factor i)
  inside := by
    rintro i (j | j) x hx
    · exact A.inside i j (left_mem hx).2
    · exact B.inside i j (right_mem hx).2
  apart i := toggle_apart (A.apart i) (B.apart i)
  full i x hx := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj⟩ := A.full i x hx
      exact ⟨.inl j,by simpa [toggle,hi] using hj⟩
    · obtain ⟨j,hj⟩ := B.full i x hx
      exact ⟨.inr j,by simpa [toggle,hi] using hj⟩
  subset := by
    rintro i (j | j) x hx
    · obtain ⟨hi,hx⟩ := left_mem hx
      simpa [toggle,hi] using A.subset i j hx
    · obtain ⟨hi,hx⟩ := right_mem hx
      simpa [toggle,hi] using B.subset i j hx
  disjoint i := toggle_apart (A.disjoint i) (B.disjoint i)
  cover := by
    rintro i (j | j) x hx
    · obtain ⟨hi,hx⟩ := left_mem hx
      obtain ⟨k,hk⟩ := A.cover i j x hx
      exact ⟨.inl k,by simpa [toggle,hi] using hk⟩
    · obtain ⟨hi,hx⟩ := right_mem hx
      obtain ⟨k,hk⟩ := B.cover i j x hx
      exact ⟨.inr k,by simpa [toggle,hi] using hk⟩
  small i := toggle_small (A.small i) (B.small i)
  bound := by
    rintro i (j | j)
    · exact A.bound i j
    · exact B.bound i j

variable {E U : Type} {g : E → H → unitInterval} {h : U → G → unitInterval}

def heights (g : E → H → unitInterval) (h : U → G → unitInterval) (e : E × U) :
    H ⊕ G → unitInterval := Sum.elim (g e.1) (h e.2)

theorem heights_uniform [Fintype H] [Fintype G] [MeasurableSpace E] [MeasurableSpace U]
    {π : Measure E} {ρ : Measure U} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (hg : MeasurePreserving g π volume) (hh : MeasurePreserving h ρ volume) :
    MeasurePreserving (heights g h) (π.prod ρ) volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : H ⊕ G => unitInterval)).comp (hg.prod hh)

theorem Second.choice_rows (X m : ℝ) (g : E → H → unitInterval) (h : U → G → unitInterval) :
    (fun i σ e => (A.choice S B).rows X m i σ (heights g h e)) =
      Draw.together (Draw.muted S fun i σ e => A.rows X m i σ (g e))
        (Draw.muted Sᶜ fun i σ e => B.rows X m i σ (h e)) :=
  toggle_signal
    (g := fun i e j => Real.sqrt (A.factor i j * (m * (1 + (g e (A.parent i j) : ℝ))) / X))
    (h := fun i e j => Real.sqrt (B.factor i j * (m * (1 + (h e (B.parent i j) : ℝ))) / X))
    S A.cell B.cell (fun i e j => Real.sqrt
      ((A.choice S B).factor i j * (m * (1 + (heights g h e ((A.choice S B).parent i j) : ℝ))) / X))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
