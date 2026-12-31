module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Tracks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each side of the comparison has its own original spacing,
its own circle list and its own superlinear exponent. The common
spacing is used only for the middle measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric Filter
open Refined.Cell (envelope)
open Refined.Dyadic (step cost Original)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {φ : ℂ → ℂ} {F : Pencil}
    {K : Finset (ℂ × ℝ)} {A E : Set ℂ} {t u R a b s η : ℝ}

structure Scene (G : Ground H) (x : H) (t u : ℝ) : Prop where
  state : Surface.State G x t
  ratio : u ∈ Ioo (1:ℝ) 2
  unit : ‖x‖ = 1
  vacuum : ‖G.vacuum‖ = 1
  ordinary : Reading.Ordinary (placed (planeNet G.net) t) x G.vacuum u
  decay : Dyadic.Decay (placed (planeNet G.net) t) x G.vacuum

structure Enclosed (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ) (A E : Set ℂ) : Prop where
  outer : Cap.Window u A
  target : Cap.Window u E
  large : ball 0 (5/2) ⊆ A
  small : E ⊆ ball 0 2
  exactness : ExactWindow M u A E
  inside : Reading.Inside M A x Ω E

theorem Enclosed.sub (h : Enclosed M x Ω u A E) : E ⊆ A :=
  h.small.trans ((ball_subset_ball (by norm_num : (2:ℝ) ≤ 5/2)).trans h.large)

def Priced (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (K : Finset (ℂ × ℝ))
    (E : Set ℂ) (s R η : ℝ) : Prop :=
  ∃ C r : ℝ, Refinement.Length E C ∧ 0 ≤ r ∧ Budget M x Ω (K.card+1) s R r ∧
    C * Boundary.multiplier 100 100 * r = η*s

theorem prices (h : Dyadic.Decay M x Ω) (he : Transverse.Circles (frontier E))
    (K : Finset (ℂ × ℝ)) (hr : 24 ≤ R) :
    ∃ η : ℝ → ℝ, Tendsto η (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), Priced M x Ω K E s R (η s) := by
  obtain ⟨C,_,hl⟩ := Refinement.length_exists he
  obtain ⟨D,γ,hD,hγ,hb⟩ := h (3*(14*(K.card+1))) R (by linarith only [hr])
  refine ⟨fun s => C*Boundary.multiplier 100 100*D*s^γ,?_,?_⟩
  · have hu := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).rpow_const
      (.inr hγ.le)
    simpa only [Real.zero_rpow hγ.ne',mul_zero,id_eq] using
      hu.const_mul (C*Boundary.multiplier 100 100*D)
  filter_upwards [hb,self_mem_nhdsWithin] with s hs hp
  change 0 < s at hp
  exact ⟨C,Dyadic.cost D γ s,hl,by unfold Dyadic.cost; positivity,hs,by unfold Dyadic.cost; ring⟩

local notation "P" => placed (planeNet G.net) t

theorem Scene.install [TopologicalSpace.SeparableSpace H] (h : Scene G x t u)
    (e : Enclosed P x G.vacuum u A E) (g : Ruler (envelope u) φ F)
    (hk : Original (envelope u) E K) (hs : Scale K F a b s R)
    (hp : Priced P x G.vacuum K E s R η) :
    ∃ w : Setup P x G.vacuum u a b φ A E,
      |w.value - (constant P x G.vacuum A E + w.alternate)| ≤ η := by
  obtain ⟨C,r,hl,hr,hc,he⟩ := hp
  obtain ⟨w⟩ := build h.state h.vacuum h.ratio h.unit h.ordinary (hs.pos.trans_le hs.first.1)
    (by linarith only [hs.first.2,hs.small,hs.pos]) (hs.pos.trans_le hs.second.1) g e.outer e.target
  exact ⟨w,(mul_le_mul_iff_left₀ hs.pos).mp
    ((w.price g hs hk e.large e.small e.exactness e.inside hl hr hc).trans_eq he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
