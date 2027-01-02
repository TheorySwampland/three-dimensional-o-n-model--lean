module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Belt.Cost.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one scalar reading first, with a uniform bound for every observing algebra containing its required ball neighborhoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt

open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Refined.Blend (Growth fee Polynomial Affine)
open Refined.Valuation (Cut observed four)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open Refined.Surface (State)
open Cap.Window (Measurement Fixture ring)
open Cap.Passage (Stream)
open Cap.Local (ray ray_unit ray_spec)
open scoped InnerProductSpace ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω x y z v : H} {X : ℕ → H} {G : Ground H} {B : VonNeumannAlgebra H}
    {ι : Type} [DecidableEq ι] [Fintype ι]
    {M : Set ℂ → VonNeumannAlgebra H} {E T : Set ℂ}
    {s u a b d δ i o C t : ℝ} {c : ℂ} {D : ι → Set ℂ}
    {f g : Finset (Finset ι) → ℝ}

local notation "W" => placed (planeNet G.net) s
local notation "E₀" => ball c b
local notation "T₀" => ring c i o

open Refined.Congruence (Catalog straight list)
open Refined.Dyadic (step)
open Atlas (borders)
variable {P V R : ℝ} {K : Finset (ℂ × ℝ)}
variable [TopologicalSpace.SeparableSpace H]

def Single (G : Ground H) (y : H) (s u : ℝ) (c : ℂ) (b a P : ℝ) : Prop :=
  ∀ δ i o, Pair (placed (planeNet G.net) s) u c b δ i o →
    64*δ ≤ 1 → 128*δ ≤ b → 4*a ≤ δ →
    ∃ F, ∀ B, Local.Room (placed (planeNet G.net) s) (ring c i o) B a →
      Survey.Face G y s u c b δ i o a B F ∧ Fast.Test B G.vacuum F P 31

theorem single (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (h : Fit.Program W G.vacuum (3*16) C a) (hC : 0 ≤ C)
    (q : Atlas.Bill W G.vacuum u c b a V R K) (hV : 0 < V) (ha : 0 < a)
    (hP : Cost.total V C * (1/a)^35 ≤ P)
    (hj : ∀ J : Finset (ℂ × ℝ), J.card ≤ 4 → Catalog a 12 (J : Set (ℂ × ℝ)) →
      ∃ d ∈ Icc a (2*a), Catalog a R (list K straight a d) ∧ Catalog a 12 (Congruence.source J d)) :
    Single G y s u c b a P := by
  intro δ i o hp hs hb hm
  obtain ⟨d,hd,hk,hl⟩ := hj _ Atlas.card (Atlas.base hp hs hb ha (by linarith only [ha,hm]))
  obtain ⟨ι,hu,hv,D,f,w,hf⟩ := Local.fixture m hΩ hy ho hp ha
    (by linarith only [hm,ha]) (ha.trans_le hd.1)
  refine ⟨Survey.form W G.vacuum u a E₀ (ring c i o) D,fun B hw => ?_⟩
  have hh := hw.balls (m.net.placed m.scale) ha
  refine ⟨⟨⟨ι,hu,hv,D,f,w,rfl⟩,hh⟩,Local.test m hr w hw.base hh ?_⟩
  intro r hr Y hY hn hx g hg
  exact (Cost.combine h hC q hV hp hs w.scale hd hg w.core w.hull hw hf hl hk hr hY hn hx).trans
    (mul_le_mul_of_nonneg_right hP (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Belt
end
