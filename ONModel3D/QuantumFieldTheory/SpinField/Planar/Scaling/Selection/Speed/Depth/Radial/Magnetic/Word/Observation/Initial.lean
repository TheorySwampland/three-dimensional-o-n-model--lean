module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Variation

/-! The moving local comparison applies uniformly to every start and to both local records in a fine extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
open Filter Real Meet
open Chain.Scale.Report (gap)
open scoped Topology
variable {l : Filter ℕ} {a : ℕ → ℝ} {D : ℕ} {v z : ℕ → ℤ → Letters A}
    {Z : Detector A X}

variable [Nonempty A] [MeasurableSingletonClass A]

set_option maxHeartbeats 650000 in
theorem initial (ha : PositiveScale l a)
    (hc : Consistent U) (hv : Actual.Drift.Variation l a Z v z U) (D B r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ s in l, ∀ (i : ℤ), i.natAbs ≤ B*depth a D s →
      ∀ {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
        Near B (depth a D s) F → tested U s i (v s i) (gap Z v z s 0) k F ≤ a s^r := by
  filter_upwards [hv (capacity B D) r] with k hk
  filter_upwards [hk,fit ha D B] with s hs hw i hi S I _ F hn
  obtain ⟨b,hb,n,hn,T,hT,t,G,hG⟩ := hn
  have hb' := Critical.Cut.box_subset (Nat.floor_mono (exp_le_exp.mpr hw.1)) (Toll.packed hb)
  have hn' : (n:ℝ) ≤ window a s ^ (capacity B D) := by
    have hv : (n:ℝ) ≤ (depth a D s:ℝ)^B := by exact_mod_cast hn
    exact hv.trans hw.2
  refine (post hc (Toll.project hG)).trans (bounded ?_ G)
  intro f hf
  exact hs i (time hw.1 hi) n hn' b hb' T hT f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
