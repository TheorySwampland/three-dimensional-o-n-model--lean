module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Series.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For either main disk, eventual alignment and any positive
reserve suffice for strong convergence of the magnetic reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series

open Real
open Cap.Pass (coefficient)
open Twist.Log (loss)
open Refined.Dyadic (step)

variable {a A b q l s t δ : ℝ} {m n : ℕ}

open Set Filter Metric
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Reservoir (Charts)
open Twist.Subchart (Frame Reads)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B P Q R : VonNeumannAlgebra H} {Ω x y z : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {M : Set ℂ → VonNeumannAlgebra H}
    {κ A₀ : ℝ} {N : ℕ} {E T : Set ℂ} {w : ℕ → H}

variable [TopologicalSpace.SeparableSpace H] [K.HasOrthogonalProjection]

theorem main (g : Mesh.Input M Ω) (f : Charts M Ω U K q)
    (hb : conjugate U B = B) (hk : Nest.Reduces u v K)
    (hr : Window.Room M T B) (he : T.Nonempty) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (ht : 0 < t) (ha : Select.Aligned κ t E) (hc : Transverse.Circles (frontier E))
    (hw : ∀ᶠ n in atTop, Sample u v M κ (step t n) E T P Q R (w n)) :
    ∃ z, z ∈ K ∧ Tendsto (fun n => K.starProjection (w n)) atTop (𝓝 z) := by
  obtain ⟨l,hi,hl⟩ := (hr.balls.and self_mem_nhdsWithin).exists
  change 0 < l at hl
  obtain ⟨δ,hδ,hd⟩ := Refinement.length_exists hc
  obtain ⟨J,hJ,hj⟩ := ha
  obtain ⟨R₀,hR,h₁⟩ := Dyadic.bounded J
  obtain ⟨A,ε,hA,hε,h₂⟩ := Lever.uniform g.net g.detects (J.card+36) hR
  have h₃ := ((Dyadic.tends ht).mono_right nhdsWithin_le_nhds).eventually_lt_const
    (show 0 < min (l/100) (min ε 1) by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hw.and (hj.and h₃))
  have hs (n : ℕ) (hn : m ≤ n) : step t (n+1) < ε ∧ step t (n+1) ≤ 1 := by
    have h := (lt_min_iff.mp (hm _ (Nat.le_succ_of_le hn)).2.2).2
    exact ⟨(lt_min_iff.mp h).1,(lt_min_iff.mp h).2.le⟩
  have h : Plan M Ω B κ t E T m (J.card+36) l A R₀ δ := by
    refine ⟨ht,he,hδ.le,hA,hl,hi,?_,?_,?_,?_⟩
    · linarith only [(lt_min_iff.mp (hm m le_rfl).2.2).1]
    · exact fun n hn => h₂ _ ⟨Dyadic.pos ht _,(hs n hn).1⟩
    · exact fun n hn => hd _ (Dyadic.pos ht _) (hs n hn).2
    exact fun n hn _ _ _ hcut => Dyadic.small hJ hκ (hm n hn).2.1
      (Dyadic.pos ht _) (hs n hn).2 hR h₁ hcut
  exact h.limit g f hb hk (fun n hn => (hm n hn).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Series
end
