module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Visit

/-! The same accepted axis window provides the law of the final sensor at
the restart cut. The initial microscopic letters use that precise law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Filter Finset MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (one grouped combine extent power)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m n L : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : Tier.Route B (Word B m)}
    {κ η : ℝ}

omit [Nonempty B] in
private theorem transport_report {M : ℕ} {P : Sensor B 0 L} {Q : Sensor B 0 M}
    {p : Letters B} (e : L = M) (h : P.read = Q.read)
    (hr : Reported ν p P κ η) : Reported ν p Q κ η := by
  subst M
  have he : P = Q := by
    rcases P with ⟨x,_,_⟩
    rcases Q with ⟨y,_,_⟩
    change x = y at h
    subst y
    rfl
  exact he ▸ hr

theorem final_report {ℓ : ℕ → ℕ} {p : Letters B} {k : ℕ}
    (P : ∀ i, Sensor B 0 (ℓ i)) (hr : Reported ν p (P (k+1)) κ η)
    (hℓ : ∀ i, ℓ (i+1) = combine m (ℓ i))
    (he : ∀ i < k+1, ∀ σ, (P (i+1)).read σ = (one (P i) m (fun _ => r.kernel)).output.read σ) :
    Reported ν p (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) (P 0) k).output κ η :=
  transport_report (Spin.family_radius hℓ k)
    (funext (Spin.family_read he (Nat.lt_succ_self k))) hr

open Carrier.Spin.Drive (Spans)

variable {ι : Type} {l : Filter ℕ} {F : Filter ι} {a K : ι → ℕ}
    {p : ℕ → Letters B} {P : ∀ i, Sensor B 0 (Chain.radius m L i)}

theorem reports (h : Spans l F a K)
    (hr : ∀ᶠ i in l, Reported ν (p i) (P i) κ η)
    (hs : ∀ᶠ i in l, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel ∧
      r.Valid (grouped (P i) m) η) :
    ∀ᶠ u in F, ∀ i n : ℕ, i+n ≤ 3*K u+1 →
      ValidRun ν r κ η n (p (a u+i)) (P (a u+i)) ∧
      ∀ k < n, Reported ν (p (a u+(i+k+1)))
        (Recovery.Layer.Band.Tree.iterate (fun _ => r.kernel) (P (a u+i)) k).output κ η := by
  filter_upwards [visits h hr hs,h _ hr,h _ hs] with u hu hv hw
  intro i n hn
  refine ⟨hu i n hn,?_⟩
  intro k hk
  have ht : Reported ν (p (a u+(i+k+1))) (P (a u+i+(k+1))) κ η := by
    rw [add_assoc (a u) i,← add_assoc i k]
    exact hv _ (by omega)
  refine final_report (ℓ := fun j => Chain.radius m L (a u+i+j))
    (fun j => P (a u+i+j)) ht (fun _ => rfl) ?_
  intro j hj σ
  have he : P (a u+i+j+1) = Tier.coarse (grouped (P (a u+i+j)) m) r.kernel := by
    rw [add_assoc (a u) i j]
    exact (hw _ (by omega)).1
  change (P (a u+i+j+1)).read σ = _
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
