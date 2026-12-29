module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! Every finite detector on the running lattice letters has a
step tending locally to zero. At each nearby cluster point the
same restart rule has a limit, possibly depending on that point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

open Reference

variable [MeasurableSingletonClass A] {p : RealTest} {Q : FieldLaw 2} {w : ℕ → ℝ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem detector (u : Rule hν hS h hψ freq δ τ g m z t)
    (hp : p ≠ 0) (hm : 0 < m)
    (hw : Meet.PositiveScale atTop w)
    (hr : ∀ μ, Reserve (axis ν S p μ m L) w)
    (ha : ∀ᶠ n in axis ν S p Q m L, accepted ν g m z t L n)
    (D : Detector (A × Tag.Bits) X) :
    let q := letters hν S h ψ freq g m z t L
    ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧
      r =ᶠ[axis ν S p Q m L] fun n => D.read (q (n+1)) - D.read (q n) := by
  intro q
  refine extend hν hS hp (log_width hm) ha ?_
  intro μ hμ hne hallowed
  let l := axis ν S p μ m L
  have hw' : Meet.PositiveScale l w :=
    ⟨hw.pos.filter_mono inf_le_left,hw.zero.mono_left inf_le_left⟩
  have hback (k : ℕ) : Tendsto (fun n => n-k) l l := by
    have he : (fun n => n-k) = move (-(k:ℤ)) := by
      funext n
      unfold move
      omega
    rw [he]
    exact Reserve.move hw' (hr μ) _
  obtain ⟨c,hc⟩ := joint_neBot hν hS hp hμ
  obtain ⟨T,hT⟩ := u.limit hp hμ hc hm L hback hallowed
  have he : Tendsto (fun n => entries (q n)) l (𝓝 T) :=
    tendsto_pi_nhds.mpr fun V => tendsto_pi_nhds.mpr fun v => (hT V v).1
  have hs : Tendsto (fun n => D.read (q n)) l (𝓝 (D.eval T)) :=
    (D.continuous_eval.tendsto T).comp he
  have hs' := hs.comp (Reserve.move hw' (hr μ) 1)
  simpa only [Function.comp_apply,move_one,sub_self] using hs'.sub hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap
