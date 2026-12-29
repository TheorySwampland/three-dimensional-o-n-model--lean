module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Merge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the physical sequence before choosing any time shift,
ratio or mesh. All bounded comparisons and the exterior finiteness
are obtained from the given source on the same refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Filter MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open UniqueCFT.Modular.Inclusion (Ground)
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Time
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Observation (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Ω : H) (P : Net H) (t : ℕ → ℝ) : Prop where
  state : IsFreeBoundaryState betaChi ν
  large : Tendsto t atTop atTop
  unit : ‖Ω‖ = 1
  planar : PlanarLocal (planeNet P)
  rigid : PlanarRigid Ω (planeNet P)
  horizontal : HorizontalRemoval P
  circles : ∀ r : ℝ, 0 < r → CircleCover (planeNet P) r
  outer : Notch.Outer (planeNet P)
  exterior : Isolated.ExteriorFinite Ω (planeNet P)
  dilate : ∀ s : ℝ, 0 < s → PlanarMap Ω (planeNet P) (planeNet P) (fun z => s • z)
  pairs : Curve.PairTransfer (entropy ν) (fun n => exp (t n)) Ω (planeNet P)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {Ω : H} {P : Net H} {κ : ℝ}

theorem observe [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {U : Ultrafilter ℕ} {V : Filter Light.Index} [V.NeBot]
    (hν : IsFreeBoundaryState betaChi ν) (q : Lower.Source G t V)
    (hU : (U : Filter ℕ) ≤ atTop) (hV : V ≤ Light.mesh U) (ht : Tendsto t atTop atTop)
    (hs : ∀ s : ℝ, 0 < s →
      PlanarMap G.vacuum (planeNet G.net) (planeNet G.net) (fun z => s • z)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ Observation ν G.vacuum G.net (t ∘ j) := by
  have h₀ := ht.mono_left hU
  obtain ⟨j,hj,he⟩ := select hν q.pairs q.enlarged hV hU h₀
    q.unit q.planar (q.circles 1 one_pos)
  exact ⟨j,hj,hν,ht.comp hj.tendsto_atTop,q.unit,q.planar,q.rigid,q.horizontal,
    q.circles,q.outer,q.pairs.exterior hV h₀ q.unit q.planar q.outer,hs,he⟩

theorem Observation.shift (q : Observation ν Ω P t) (hκ : κ ∈ Ioo (1:ℝ) 2) (u : ℝ) :
    Curve.PairTransfer (entropy ν) (fun n => (κ+1)*exp (t n+u)) Ω (planeNet P) := by
  have hs := mul_pos (add_pos (zero_lt_one.trans hκ.1) one_pos) (exp_pos u)
  have h := scale q.pairs q.unit hs (q.dilate _ hs)
  simpa only [exp_add,mul_left_comm (κ+1)] using h

theorem Observation.grow (q : Observation ν Ω P t) (hκ : κ ∈ Ioo (1:ℝ) 2) (u : ℝ) :
    Tendsto (fun n => (κ+1)*exp (t n+u)) atTop atTop :=
  (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right atTop u q.large)).const_mul_atTop
    (add_pos (zero_lt_one.trans hκ.1) one_pos)

theorem Observation.condition [TopologicalSpace.SeparableSpace H]
    (q : Observation ν Ω P t) {F G : ℝ → Set ℂ} {R r d : ℝ} {b : Prop}
    (hκ : κ ∈ Ioo (1:ℝ) 2) (hf : Nested F) (hg : Nested G)
    (hfg : Facing (F κ) (G κ)) (hgf : Facing (G κ) (F κ))
    (g : Price.Shape R r d b (F κ \ G κ) (F κ ∩ G κ) (G κ \ F κ))
    (he : Label Ω (planeNet P) F G κ) (u : ℝ) :
    amount Ω (planeNet P) (F κ ∩ G κ) (F κ) (G κ) ≠ ⊤ ∧
      Tendsto (fun n => Curve.reading (entropy ν) ((κ+1)*exp (t n+u))
        (F κ ∩ G κ) (F κ \ G κ) (G κ \ F κ)) atTop
        (𝓝 (amount Ω (planeNet P) (F κ ∩ G κ) (F κ) (G κ)).toReal) :=
  he.condition q.state (q.shift hκ u)
    (fun _ => mul_pos (add_pos (zero_lt_one.trans hκ.1) one_pos) (exp_pos _))
    (q.grow hκ u) q.unit q.planar q.circles q.horizontal q.rigid hf hg hfg hgf hκ g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
