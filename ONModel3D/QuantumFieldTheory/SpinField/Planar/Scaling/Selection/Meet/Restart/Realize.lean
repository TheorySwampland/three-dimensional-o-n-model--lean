module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-! Keep all positive-depth visits to the same stationary law.
The requested tolerance and the localization tolerance are imposed
before the alphabet and channel are selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open Reference Reading Reading.Orbit MeasureTheory Filter NonGaussian Stress Critical
open Recovery.Letter Recovery.Layer.Band Equator.Window
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {Δ : ℝ} {η : ℝ}

def Visits {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {m : ℕ} {K : Channel (width m) B}
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ)
    (hk : Mixing.Interior K) (u : Letters B) : Prop :=
  ∀ t j, 17 ≤ j → Tree.Visits ν u.toMeasure id (Tree.power (Terminal.rule hk) t) j η

theorem realize (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hη : 0 < η) :
    ∃ (ε : ℝ) (c : Spacing) (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (_ : Nonempty A) (f : Piece.Row q r → RealTest)
      (R : Tag.Vector (Piece.Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (h : Tag.Fits ν ε f R e d), 0 < ε ∧ ε ≤ η ∧ (joint hν S p μ c).NeBot ∧
      ∀ {ψ : RealTest} (hψ : ∀ x, 1/2 < ‖x‖ → ψ x = 0) (freq : ℝ)
        {m : ℕ} {K : Channel (width m) (A × Tag.Bits)} {T : Table (A × Tag.Bits)}
        (hk : Mixing.Interior K),
        (∀ V x, Tendsto (fun n => entries (K.push^[n] ((reader h ψ freq).sensor.draw
          (μ.map (fun ω => c.val • ω)))) V x) atTop (𝓝 (T V x))) →
        Matched hν hS p μ c hk (tight h freq hψ) d →
        ∃ (u : Letters (A × Tag.Bits)) (hu : Stationary K T u),
          Mixing.Bound u 4200 ∧ Nonempty (Estimates hu.fixed) ∧ Visits ν η hk u := by
  obtain ⟨δ,hδ,hpred⟩ := Terminal.prediction hν hS hμ hΔ
  obtain ⟨c,hc⟩ := joint_neBot hν hS hp hμ
  have hε := lt_min hδ hη
  obtain ⟨q,r,A,fa,ma,sa,f,R,e,d,h⟩ := select hν (Ramp.Shell.average_free hν) hε
  have ha := (R 0).nonempty
  refine ⟨min δ η,c,q,r,A,fa,ma,sa,ha,f,R,e,d,h,hε,min_le_right _ _,hc,?_⟩
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  intro ψ hψ freq m K T hk he hm
  let U := reader h ψ freq
  have ht := tight h freq hψ
  have hv : Tendsto (fun L => law ν S (boxUnit hν) (mesh L)) (joint hν S p μ c)
      (𝓝 (μ.map (fun ω => c.val • ω))) := tendsto_comap.mono_left inf_le_right
  have hs := (regular h ψ freq).samples ht hS (R := id) hv
  have hw := (stable h freq hψ hν hS).passes hm
  have hhom : Homogeneous (U.sensor.draw (μ.map fun ω => c.val • ω)) := by
    rw [← draw_rescale]
    exact homogeneous hΔ _
  obtain ⟨u,hu,_⟩ := K.stationary_of_iterate hhom he
  rw [← hu.table] at he
  have hall : Visits ν (min δ η) hk u := fun t j hj => hs.visits hk he (hw j hj) t
  have h₁ : Visits ν δ hk u :=
    fun t j hj => Separation.relax (hall t j hj) (min_le_left _ _)
  have h₂ : Visits ν η hk u :=
    fun t j hj => Separation.relax (hall t j hj) (min_le_right _ _)
  rw [← draw_rescale] at he
  have hu' := (ht.rescale c).local
  obtain ⟨E,_⟩ := hpred hk hu.fixed hu' he h₁
  exact ⟨u,hu,(hu'.bound hν hS hμ hΔ).iterate (by norm_num) hk (width_pos _) he,⟨E⟩,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
end
