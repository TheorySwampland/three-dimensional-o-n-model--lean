module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Approximation

/-! Recover the actual comparison input from the local report distances, approximation and Taylor tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer

open Reference Asymptotics Filter Meet
open scoped Classical Topology
open Clipping Detection Green Resolvent Posterior Trajectory Coupling Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X]
    {B : Reading.Tests A E} {l : Filter ℕ} {w : ℕ → ℝ} {m : ℕ}
    {q p : ℕ → ℤ → Letters A} {b : Base ℕ V (E →L[ℝ] ℝ)}
    {Y : ℕ → ℤ → X} {d : ℕ → ℕ → ℝ} {c : ℝ} {v : ℕ → ℤ → V}
    {Q : ∀ s i, Sample B (q s i)} {L : Exhaustion}

theorem comparison (hw : PositiveScale l w) (hm : 0 < m)
    (hy : Tendsto (fun s => Y s 0) l (𝓝 0))
    (hd : ∀ n, 1 ≤ d 2 n) (hc : 0 ≤ c)
    (ha : ∀ s i, (Q s i).Approximation L (d 2) c)
    (ht : Compare.Tests l Y w m (reports L Q p) d v)
    (h : let a := scale (fun s => Y s 0) w m
      ∀ H : ∀ s i, (reports L Q p s i).Control (d 2) c,
      Reports l a (reports L Q p) d →
      (∀ i : Position l a, Input l a (fun s => v s (i.val s))) →
      (∀ i : Position l a, Input l a (fun s =>
        corrected b.law H s (i.val s) - b.law s (i.val s))) →
      b.Taylor l a v (corrected b.law H)) :
    Comparison l (scale (fun s => Y s 0) w m) Q L b p := by
  let H : ∀ s i, (reports L Q p s i).Control (d 2) c :=
    fun s i => (Q s i).control (p s i) hd hc (ha s i)
  have hn := hw.pos.mono fun _ hi => hi.le
  have hs : Small l (fun s => Y s 0) w := ⟨hy,hw.zero,hn⟩
  have hp := hs.positive hw.pos hm
  have hr := ht.reports hn
  have hv := ht.input hn hp
  exact ⟨v,d,c,H,hr,hv,h H hr hv (hr.input hp H b.law)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer
end
