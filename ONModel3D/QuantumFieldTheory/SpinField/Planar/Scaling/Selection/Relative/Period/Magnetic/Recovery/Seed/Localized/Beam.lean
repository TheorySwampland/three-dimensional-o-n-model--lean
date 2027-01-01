module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Compensated
import Mathlib.Tactic.Linarith

/-! Bundle the two satellite replacement identities used in the comparison. The choice of test direction and of exterior locations comes later. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Power (shift)
open Slot (point)
open Initial.Window (shrink)
open Placement (empty)
variable {γ : ℝ} {A : Type} [Fintype A]
    {r : Room F q η γ} {P : Probes n F q}
    {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}

structure Beam (r : Room F q η γ) (P : Probes n F q)
    (U : Values n (A → Mass F q)) (g : Fin 2 → A → ℝ) where
  placement : Slot.Placement F q
  factor : Jet ℂ n
  amplitude : Jet ℂ n
  center : Jet ℂ n
  tail : Fin 2 → ℕ → Values n (Mass F q)
  replace : ∀ i m O, Book.Remote F O →
    pair (P O) (fun j => shrink r m (markedSlot U g i j)) =
      pair (P O) (tail i m)
  limit : ∀ i, Tendsto (fun m => shift (factor^m) (tail i m)) atTop
    (𝓝 (Power.pure (amplitude * center) (point η (r.centerLeg placement i))))

theorem shift_pure {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (s t : Jet ℂ n) (x : X) :
    shift s (Power.pure t x) = Power.pure (s*t) x := by
  refine expand_ext fun f => ?_
  rw [Power.evaluate_shift,Power.evaluate_pure,Power.evaluate_pure,mul_smul_comm]

namespace Beam

variable (b : Beam r P U g) (j : ℕ)

def gain := b.factor^j * (b.amplitude * b.center)

def vector (i : Fin 2) (d : ℕ) := shift (b.factor^d) (b.tail i (d-j))

theorem vector_limit (i : Fin 2) :
    Tendsto (b.vector j i) atTop
      (𝓝 (Power.pure (b.gain j) (point η (r.centerLeg b.placement i)))) := by
  have ht : Tendsto (fun d => d-j) atTop atTop := tendsto_atTop.2
    (fun a => (eventually_ge_atTop (a+j)).mono fun _ h => by omega)
  have hh := ((shift (b.factor^j)).continuous.tendsto _).comp ((b.limit i).comp ht)
  rw [shift_pure] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop j] with d hd
  simp only [Function.comp_apply,shift_chain,← pow_add,Nat.add_sub_of_le hd,vector]

variable {R : Family → Jet ℂ n}

theorem measured (p : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    (h : Plan F q x j l) (c : Fin k → Fin 2) (d : ℕ)
    (v : Values n (Mass F q)) :
    pair (P empty) (multiply n ((h.layout 0 ∅).product η r.fit.one r.upper)
      (Fin.cons v (fun i => b.vector j (c i) d))) =
      (b.factor^d)^k * pair (P empty)
        (multiply n ((h.layout (d-j) univ).product η r.fit.one r.upper)
          (Fin.cons v (markedSlot U g ∘ c))) := by
  exact (reinsert r p hr h (d-j) v (U := markedSlot U g ∘ c)
    (W := fun i => b.tail (c i) (d-j)) (fun i => b.replace (c i) (d-j)) (b.factor^d)).symm
end Beam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
