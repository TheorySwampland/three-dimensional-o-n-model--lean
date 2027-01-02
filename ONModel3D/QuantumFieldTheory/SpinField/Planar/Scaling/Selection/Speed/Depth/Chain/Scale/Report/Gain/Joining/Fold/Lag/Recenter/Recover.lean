module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Step

/-! Recover all lags at one Taylor order by testing the selected lag and every direction inside the same speed ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series
open Move
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ℕ} {w : ℕ → ℝ}
    {k b : ℕ} {d : ℕ → X} {D : ℕ → Family ℕ X Y}

abbrev Probe (X : Type) := (ℕ × ℕ) × X

theorem probe_span (X : Type) :
    Span (selected l w b ×ˢ ⊤) l w b (fun z : Probe X => z.1.1) (fun z => z.1.2) := by
  have ht : Tendsto Prod.fst (selected l w b ×ˢ (⊤ : Filter X)) (selected l w b) := tendsto_fst
  have hh : ∀ᶠ z in selected l w b, z.2 ≤ depth w b z.1 + 1 :=
    selected_iff.mpr (.of_forall fun _ _ hi => hi.trans (Nat.le_succ _))
  exact ⟨selected_first.comp ht,ht.eventually hh⟩

theorem recover (hw : PositiveScale l w) (hk : k ≠ 0)
    (he : ∀ y : Probe X → X, y =O[selected l w b ×ˢ ⊤] ((w ∘ Prod.fst) ∘ Prod.fst) →
      ∀ N : ℕ, ∀ᶠ m in atTop,
        (fun z => jet (fun z => D z.1.2 (z.1.1+1)) m y z -
          jet (fun z => D z.1.2 z.1.1) m (fun z => d z.1.1 + y z) z) =O[selected l w b ×ˢ ⊤]
            fun z => w z.1.1^N)
    (n N : ℕ) :
    ∀ᶠ m in atTop, OnWindow l w k n N b (Ordinary.centered D d m n) := by
  let y : Probe X → X := fun z => if ‖z.2‖ ≤ w z.1.1 then z.2 else 0
  have h : Span (selected l w b ×ˢ ⊤) l w b
      (fun z : Probe X => z.1.1) (fun z => z.1.2) := probe_span X
  have hy : y =O[selected l w b ×ˢ ⊤] ((w ∘ Prod.fst) ∘ Prod.fst) := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [h.visit.eventually hw.pos] with z hz
    unfold y
    split
    · assumption
    simpa only [norm_zero,Function.comp_apply] using! hz.le
  filter_upwards [he y hy (N+n+1),eventually_ge_atTop n] with m hm hn
  refine interpolate hw hk (fun z => D z.2 z.1) (fun z => D z.2 (z.1+1)) hn ?_
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp (lower_power (h.scale hw) hm)
  filter_upwards [selected_iff.mp hp] with s hs i hi x hx
  have h₀ := h (hs i hi) (eventually_top.mp hq x)
  have hx' : y ((s,i),x) = x := ite_eq_left hx
  simp only [jet,Function.comp_apply,hx'] at h₀
  exact (le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
