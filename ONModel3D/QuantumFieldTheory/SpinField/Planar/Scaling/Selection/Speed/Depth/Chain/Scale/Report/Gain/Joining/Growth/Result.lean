module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Orbit

/-! A uniform bound on all terminal screens gives a common exponential
spatial rate for the projected physical orbit. Its cost grows by volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent width_extent)
open History (Stage)
open Carrier.Balance (Book)
open Joining.Projection (Bounds Adjoint)
open Recovery.Letter.Restart.Symmetry (Group3)
open Tier (Slim Respects)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m i j k L₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {d D c C : ℝ}
    (x : Passage.Process β a t s)

open Joining.Projection (endRate endRate_pos endCost)
open Passage (projectedCost project_slim)

variable {x}

theorem orbit_slim (hK : Respects β K) (hm : 1 ≤ m)
    (hc : 0 < c) (hC : 0 < C) (L₀ : ℕ) (hk : 2 ≤ k) (hd : 0 < d) :
    ∃ e > (0:ℝ), ∃ E > (0:ℝ), ∀ x : Passage.Process β a t s, Inspected x L₀ c C →
      ∀ v : Hilbert (x.law 0), Slim (x.strict 0) (2*k) d D v →
      ∀ i, Slim (x.strict i) k e (E*(width m:ℝ)^(3*i)) (x.orbit hK v i) := by
  have h₂ : 2 ≤ 2*k := by omega
  have ht : 0 < a.decay (2*k) := a.decay_pos (by omega)
  let d₀ := min (d/2) (a.decay (2*k)/2)
  let D₀ := max 1 (max (projectedCost d D)
    (projectedCost (a.decay (2*k)) (2*a.amount A U m s.length (2*k))))
  have hd₀ : 0 < d₀ := lt_min (half_pos hd) (half_pos ht)
  have hD₀ : 0 < D₀ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨P,hP,hp⟩ := shielded (β := β) (a := a) (t := t) (s := s) hc hC L₀
  have h₄ : 0 < c/4 := div_pos hc (by norm_num)
  refine ⟨min d₀ (endRate k (c/4) d₀),lt_min hd₀ (endRate_pos k h₄ hd₀ hk),
    2*max D₀ (endCost k (c/4) P d₀ D₀),mul_pos zero_lt_two (hD₀.trans_le (le_max_left _ _)),?_⟩
  intro x hx v hv
  apply series hm (hp x hx) h₄ hP.le hk hd₀ (x.orbit hK v) (x.addition hK) (x.orbit_succ hK v)
  · rw [x.orbit_zero]
    exact (project_slim (x.symmetric 0) hK h₂ hd hv).mono (min_le_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro i
    exact (x.addition_slim hK h₂ i).mono (min_le_right _ _)
      ((le_max_right _ _).trans (le_max_right _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
