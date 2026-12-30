module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Congruence

/-! Stationary endpoints can be compared using valid zeros only.
All comparison hypotheses survive a change outside the visit filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Reference Meet Meet.Reading Meet.Posterior
open Chain.Scale.Report (Track)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {H : Type*} [NormedAddCommGroup H] {f : X → H}
    {b m : ℕ} {K : Channel b A} {D : Detector A X}
    {sensor : X → Reader A} {src : X → Source} {tab : X → Table A}
    {κ : ℝ} {l : Filter ℕ} {w : ℕ → ℝ}
    (Φ : Family K D f sensor src tab)

theorem stationary_track (hκ : ∀ q, K.push q = q → Lower q κ)
    (ht : ∀ S y, ContinuousAt (fun x => tab x S y) 0)
    {x : ℕ → X} (hx : Tendsto x l (𝓝 0)) (hf : ∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) :
    Track l w K (Φ.letter 0) (fun s _ => Φ.letter (x s)) κ := by
  have hr (s : ℕ) := (Φ.realizes (x s) (hf s).1 (hf s).2).letter
  refine Chain.Scale.Report.fixed (fun s => hκ _ (hr s).fixed) ?_
    (.of_forall fun s => (hr s).fixed)
  intro S y
  simp only [(hr _).table,Φ.base.letter.table]
  exact (ht S y).tendsto.comp hx

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {B : Reading.Tests A E} {Λ : Exhaustion}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Sample B (z s i)}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {c : Letter.Pattern A → ℝ}

theorem stationary (hκ : ∀ q, K.push q = q → Lower q κ)
    (ht : ∀ S y, ContinuousAt (fun x => tab x S y) 0)
    (h : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ f (x s) = 0) →
      let p := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w K (Φ.letter 0) p κ →
      Layer.Comparison l (size D p z w m) Z₀ Λ t p ∧
        ObservedTable.Control l (size D p z w m) Z₀ Λ p c)
    (x : ℕ → X) (hx : Tendsto x l (𝓝 0)) (hf : ∀ᶠ s in l, f (x s) = 0) :
    let y := fun s => D.read (Φ.letter (x s)) - D.read (z s 0)
    let a := scale y w m
    Layer.Comparison l a Z₀ Λ t (fun s _ => Φ.letter (x s)) ∧
      ObservedTable.Control l a Z₀ Λ (fun s _ => Φ.letter (x s)) c := by
  let valid (y : X) := ‖y‖ ≤ Φ.radius ∧ f y = 0
  let v (s : ℕ) := if valid (x s) then x s else 0
  have hv (s : ℕ) : valid (v s) := by
    unfold v
    split
    · assumption
    exact ⟨by simpa only [norm_zero] using Φ.positive.le,Φ.center⟩
  have he : v =ᶠ[l] x := by
    filter_upwards [hx.norm.eventually_le_const (by simpa using Φ.positive),hf] with s hs hu
    exact ite_eq_left (show valid (x s) from ⟨hs,hu⟩)
  have hlim := hx.congr' he.symm
  obtain ⟨ha,hb⟩ := h v hlim hv (stationary_track Φ hκ ht hlim hv)
  let p (u : ℕ → X) := fun s (_ : ℤ) => Φ.letter (u s)
  have hp : p v =ᶠ[l] p x := he.mono fun _ h => congrArg (fun a (_ : ℤ) => Φ.letter a) h
  have hs : size D (p v) z w m =ᶠ[l] size D (p x) z w m := by
    filter_upwards [hp] with s h
    rw [size,size,scale,scale,Chain.Scale.Report.gap,Chain.Scale.Report.gap,h]
  exact ⟨Congruence.comparison hs hp ha,Congruence.observed hs hp hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
