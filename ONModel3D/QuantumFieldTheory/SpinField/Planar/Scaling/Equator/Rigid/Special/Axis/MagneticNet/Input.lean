module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Quiet

/-! Magnetic multipliers and separating frames on one realization of a
quiet supporting law make that law a conformal primary law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Orbit
open StatisticalMechanics
open Loop.Time Loop.Time.Recovery
open Light.Plane (nested_le origin localNet Hilbert)
open Light.Symmetry (Magnetic Frames)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Strong.Mesh (field)
open Selection.Speed (spacing)
open Equator.Quiet (centres width)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {t : ℕ → ℝ} {α b c γ q C : ℝ} {T : ℕ → ℝ}

/-- Every sequence realizing the law passes to one physical grid on which
the magnetic multipliers form a maximal abelian algebra with separating frames. -/
def Framed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) : Prop :=
  ∀ (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2)),
    ∃ (ρ : Measure Ξ) (_ : IsProbabilityMeasure ρ) (π : ℕ → Ξ → SpinConfiguration 2)
      (X : Ξ → Field 2)
      (r : Realization ρ ν.toMeasure Q π X fun n => field S (probeUnit ν S p) (spacing (t n)))
      (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop)
      (W : Ultrafilter (ℕ × ℕ)) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (D : VonNeumannAlgebra (Hilbert hν (nested_le U hW) (ht.mono_left hu))),
      Magnetic (origin hν (nested_le U hW) (ht.mono_left hu))
          (localNet hν (nested_le U hW) (ht.mono_left hu))
          (j r hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu (nested_le U hW) ht
            fun n => Real.exp_neg (t n)) D ∧
        Frames (origin hν (nested_le U hW) (ht.mono_left hu))
          (localNet hν (nested_le U hW) (ht.mono_left hu))
          (j r hν hS (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht) hl hn hu (nested_le U hW) ht
            fun n => Real.exp_neg (t n)) D

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hp in
theorem primary_of_calm (hf : Framed hν hS p Q) (ht : Tendsto t atTop atTop)
    (hl : Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 Q))
    (hc : Calm (Plane.entropy ν) α b c γ t) (hlo : 1 < q) (hhi : q < 3/2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q)) : Q ∈ primaryLaws ν S p := by
  have ha : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hn := (cluster_competes hν hS hp (show Q ∈ clusterLaws ν S p from ⟨_,ha,hl⟩)).1
  obtain ⟨ρ,_,π,X,r,U,hu,W,hW,D,hm,hf⟩ := hf t ht hl hn
  have he (n : ℕ) : ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := Real.exp_neg (t n)
  obtain ⟨K⟩ := physical_kinematics r hν hS ha hl hn hu hW ht he hp hlo hhi hy hd hm hf
  obtain ⟨hD,hR⟩ := quiet_laws hν hS ha hl hn hu hW ht he K hc
  exact (Trace.Grid.primary hν hS hu hW ht hl (Trace.actual_grid hν hS ha hl hn hu hW ht he)
    K hD hR hp hlo hhi hy hd).2.2.2.2

include hp in
/-- Under frames on the quiet centres, the supporting law in each orbit closure is primary. -/
theorem exists_quiet_primary (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hf : ∀ Q ∈ clusterLaws ν S p, Framed hν hS p Q) {P : FieldLaw 2}
    (hP : P ∈ centres (law ν S (probeUnit ν S p) ∘ spacing)
      (Window.table (Loop.Time.potential (Plane.entropy ν) α b) c) T (width 2048)) :
    ∃ Q ∈ primaryLaws ν S p, ∃ s : ℕ → ℝ, Tendsto (fun i => timeAct p (s i) P) atTop (𝓝 Q) := by
  have ht := (Equator.Quiet.tables hr.angle hr.rate.1 (D := 2048) (by norm_num) (by norm_num)).1
  obtain ⟨Q,hQ,s,q,hs,hlo,hhi,hy,hd,_⟩ := Axis.quiet hν hS hp hr.bounded ht hP
  have hK := Equator.Quiet.centres_subset (Equator.probe_trajectory hν hS hp) hQ
  obtain ⟨k,t,m,hk,ht,hlate,hflat,hl⟩ := hQ
  exact ⟨Q,primary_of_calm hν hS hp (hf Q hK) ht hl (hr.calm hk ht hlate hflat) hlo hhi hy hd,s,hs⟩

include hp in
/-- One physical realization of the angle estimate and frames on all cluster laws give an inversion patch. -/
theorem has_patch (hr : Ready (Plane.entropy ν) α b c T C γ)
    (hf : ∀ Q ∈ clusterLaws ν S p, Framed hν hS p Q) : ConformalFieldTheory.HasPatch ν S := by
  obtain ⟨hm,hb⟩ := Equator.Quiet.tables hr.angle hr.rate.1 (D := 2048) (by norm_num) (by norm_num)
  obtain ⟨P,hP⟩ := Equator.Quiet.centres_nonempty (Equator.probe_trajectory hν hS hp) hr.bounded hm hb
  obtain ⟨Q,hQ,_⟩ := exists_quiet_primary hν hS hp hr hf hP
  exact (primary_nonempty_iff hν hS hp).mp ⟨Q,hQ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
