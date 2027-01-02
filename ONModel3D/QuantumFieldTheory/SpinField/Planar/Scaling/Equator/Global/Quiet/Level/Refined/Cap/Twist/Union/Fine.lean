module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Union.Sequence
import Mathlib.Tactic.Linarith

/-! At sufficiently fine scales both principal margins are
resolved. The prescribed functionals then cancel on every common
exterior test before any magnetic projection is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union

open Set Metric
open Refined.Cell (envelope Resolves tile)
open Refined.Transverse (Circles)
open Refined.Refinement (Extends joined combined)
open Twist.Mesh (Input Listing)
open Twist.Subchart (Display clip)

variable {ι η : Type} [DecidableEq ι] [Fintype ι] [DecidableEq η] [Fintype η]
    {D : ι → Set ℂ} {L : η → Set ℂ} {V E : Set ℂ}
    {κ s p q u t a : ℝ} {k N n j m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H}
    {i o δ R : Bool → ℝ}

local notation "A₀" => envelope κ
local notation "V₀" => Exact.outer q u t

open Fence (hood enlarged)
open Twist.Fan (angle)
open Refined.Dyadic (step)
variable {b : Bool}

local notation "E₀" => ball (0:ℂ) (rad p q b)
local notation "I₀" => ball (0:ℂ) (i b)
local notation "O₀" => ball (0:ℂ) (o b)
local notation "E₁" => Exact.piece k p q N j true b t
local notation "O" => hood k N q u t j
local notation "A" => enlarged k N q u t j
local notation "W" => clip V₀ D
local notation "s₀" => step a n

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Loop.Time Filter

variable {G : Ground H} {τ : ℕ → ℝ} {V₁ : Filter Light.Index}
    {K : Submodule ℂ H} {U : Motion H} {d : ℝ}

local notation "M₀" => planeNet G.net
local notation "g₀" => Dome.Chart M₀ k N p q u t (1/16) Fence.span i

variable [TopologicalSpace.SeparableSpace H] {F : ℕ → Book.Index k N → H → ℝ}
    {Y : ℕ → ℕ → Bool → H → ℝ} {C : ℝ}

omit [TopologicalSpace.SeparableSpace H] in
theorem fine (h : Roots M κ p q u δ i o R) (r : Fence.Prepared k N p q u t κ a m) :
    ∀ᶠ n in atTop, m ≤ n ∧ (∀ b, 20*step a n ≤ 32*δ b) ∧
      ∀ b, step a n ≤ R b-o b := by
  have ht := (Dyadic.tends r.positive_time).mono_right nhdsWithin_le_nhds
  refine (eventually_ge_atTop m).and (Eventually.and ?_ ?_)
  · refine eventually_all.mpr fun b => ?_
    filter_upwards [ht.eventually_lt_const (h.pair b).step] with n hn
    linarith only [hn,(h.pair b).step]
  exact eventually_all.mpr fun b => ht.eventually (ge_mem_nhds (sub_pos.mpr (h.room b)))

namespace Measured

variable {F₀ : Book.Index k N → H → ℝ} {Y₀ : ℕ → Bool → H → ℝ}

omit [TopologicalSpace.SeparableSpace H] in
theorem leaf (h : Measured M Ω κ s k N p q u t i o F₀ Y₀)
    (j : Fin (count k N)) :
    F₀ (.inr (.inl j)) = (fun x => Y₀ j.val true x - Y₀ j.val false x) := by
  obtain ⟨_,_,_,_,_,rfl,rfl⟩ := h
  rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem node (h : Measured M Ω κ s k N p q u t i o F₀ Y₀)
    (n : Fin (N+1)) (j : Fin (count k n.val)) :
    F₀ (.inr (.inr ⟨n,j⟩)) = Mesh.charge M Ω k p q t n.val j.val := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := h
  rfl

theorem main (m₀ : Input M₀ G.vacuum) (f : Reservoir.Charts M₀ G.vacuum U K d)
    (hc : Corner.Circles G) (hr : Read.Dyadic.Regional G)
    (h : Roots M₀ κ p q u δ i o R) (g : g₀)
    (w : Measured M₀ G.vacuum κ s k N p q u t i o F₀ Y₀)
    (hs : s ≤ R b-o b) (hb : 20*s ≤ 32*δ b)
    (u₀ : Cyclic (M₀ (ball 0 (R b))) G.vacuum)
    (v₀ : Cyclic (M₀ (ball 0 (R b))).commutant G.vacuum) :
    ∃ y, Price.Actual u₀ v₀ (F₀ (.inl b)) y ∧
      Series.Sample u₀ v₀ M₀ κ s E₀ (Window.ring 0 (i b) (o b))
        (M₀ I₀) (M₀ E₀) (M₀ O₀) y := by
  obtain ⟨_,_,_,D,w,hF,_⟩ := w
  have he : F₀ (.inl b) = Layer.rootFee M₀ G.vacuum κ s D p q i o b := by
    rw [hF]
    cases b <;> rfl
  rw [he]
  exact root m₀ f hc hr h (w.principal g h hb) hs u₀ v₀

theorem cancel (m₀ : Lower.Source G τ V₁) (hd : Cell.Dilates G) (g : g₀)
    (r : Fence.Layout k N p q u t κ) (h : Roots M₀ κ p q u δ i o R)
    (p₀ : Input M₀ G.vacuum)
    (w : Measured M₀ G.vacuum κ s k N p q u t i o F₀ Y₀)
    (hs : 20*s ≤ u/1024) (hb : ∀ b, 20*s ≤ 32*δ b)
    (Y : Row.self (Mesh.outside M₀ u).commutant) :
    ∑ i, Book.sign i * Local.response (F₀ i) G.vacuum (Y.val G.vacuum) = 0 := by
  obtain ⟨_,_,_,D,w,hF,_⟩ := w
  obtain ⟨f,hf⟩ := w.row p₀ g.toSetting (by linarith only [hs,g.strip.positive])
    (by linarith only [hs,r.thin,g.strip.positive])
  rw [hF]
  exact (w.catalogue m₀ hd g r h hs hb).cancel hf g.toSetting Y

end Measured

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Union
end
