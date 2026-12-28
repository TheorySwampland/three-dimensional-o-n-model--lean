module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Detector

/-! Recover the mixed stationary reference and its orbit estimates
from the tagged comparison on the actual XY lattice. The same
reference supplies strict Fisher positivity and dual contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter Equator.Window
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ}

theorem recover (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hA : Ramp.Shell.Average ν) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d), 0 < ε ∧ (joint hν S p μ c).NeBot ∧
      ∀ {ψ : RealTest} (hψ : ∀ x, 1/2 < ‖x‖ → ψ x = 0) (t : ℝ)
        {k : ℕ} {K : Channel (width k) (A × Tag.Bits)} {T : Table (A × Tag.Bits)}
        (hc : Mixing.Interior K),
        (∀ V x, Tendsto (fun n => entries (K.push^[n] ((reader h ψ t).sensor.draw
          (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) →
        Matched hν hS p μ c hc (tight h t hψ) d →
        ∃ (u : Letters (A × Tag.Bits)) (hu : Stationary K T u),
          Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) := by
  obtain ⟨ε,c,hε,hc',h⟩ := box_prediction hν hS hp hμ hΔ
  obtain ⟨q,r,A,fa,ma,sa,f,R,e,d,hr⟩ := select hν hA hε
  have ha := (R 0).nonempty
  refine ⟨ε,c,q,r,A,fa,ma,sa,ha,f,R,e,d,hr,hε,hc',?_⟩
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  intro ψ hψ t k K T hc he hm
  obtain ⟨u,hu,E,_⟩ := h hc (tight hr t hψ) (regular hr ψ t) he
    ((stable hr t hψ hν hS).passes hm)
  refine ⟨u,hu,?_,⟨E⟩⟩
  rw [← draw_rescale,← hu.table] at he
  exact (((tight hr t hψ).rescale c).local.bound hν hS hμ hΔ).iterate
    (by norm_num) hc (width_pos _) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
