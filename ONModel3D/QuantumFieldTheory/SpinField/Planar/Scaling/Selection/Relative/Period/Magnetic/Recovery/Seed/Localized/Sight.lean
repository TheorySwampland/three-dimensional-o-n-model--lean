module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Beam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Snap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Annihilate
import Mathlib.Tactic.Linarith

/-! Use one measurement at depth d for every central input. The limiting functional evaluates the plain exterior with all satellite gains restored. -/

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

open Module
open Power (shift)
open Slot (point)
open Placement (empty)
open Full (Chart testAt)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Short (Cloud)

structure Sight (F : Network.Flow.Frame κ) (q : ℝ) (n : ℕ) where
  size : ℕ
  x : Cloud size
  c : Fin size → Fin 2
  j : ℕ
  l : ℕ
  plan : Plan F q x j l
  dual : Dual ℝ (Jet ℂ n)

namespace Sight

variable {γ : ℝ} {A : Type} [Fintype A] {r : Room F q η γ} {P : Probes n F q}
    {U : Values n (A → Mass F q)} {g : Fin 2 → A → ℝ}
    (b : Beam r P U g) (s : Sight F q n)

def word (s : Sight F q n) := exteriorWord s.x s.c (orbitUnit F s.j)

include r in
theorem remote (p : Slot.Placement F q) : Book.Remote F s.word := by
  exact s.plan.spread.remote r p s.c

def adjusted : Dual ℝ (Jet ℂ n) :=
  s.dual.comp (LinearMap.mulLeft ℝ ((b.gain s.j)^s.size))

def observer : Values n (Mass F q) →ₗ[ℝ] ℝ :=
  (Recovery.probe (P s.word) (s.adjusted b)).toLinearMap

def sampleAt (m p d : ℕ) : Values n (Mass F q) →ₗ[ℝ] ℝ :=
  (scan (((s.plan.fit m d).layout 0 ∅).product η r.fit.one r.upper)
    (P empty) (fun i => b.vector s.j (s.c i) (p*d)) s.dual).toLinearMap

local notation "O" => exteriorWord s.x s.c (orbitUnit F s.j)

theorem observe (v : Values n (Mass F q)) :
    s.observer b v = s.dual ((b.gain s.j)^s.size * pair (P O) v) :=
  Recovery.probe_apply _ _ _

theorem sampleAt_eq (m p d : ℕ) (v : Values n (Mass F q)) :
    s.sampleAt b m p d v =
      s.dual (pair (P empty)
        (multiply n (((s.plan.fit m d).layout 0 ∅).product η r.fit.one r.upper)
          (Fin.cons v (fun i => b.vector s.j (s.c i) (p*d))))) :=
  scan_apply _ _ _ _ _

theorem columns {p : ℕ} (hp : 0 < p) :
    Tendsto (fun d : ℕ => fun i => b.vector s.j (s.c i) (p*d)) atTop
      (𝓝 (fun i => Power.pure (b.gain s.j) (point η (r.centerLeg b.placement (s.c i))))) :=
  tendsto_pi_nhds.mpr fun i => (b.vector_limit s.j (s.c i)).comp
    (tendsto_atTop_mono (fun d => Nat.le_mul_of_pos_left d hp) tendsto_id)

variable {R : Family → Jet ℂ n} (a : Full.Chart η P R) (hr : Initial.Place.Invariant F R)
    {p m : ℕ}

theorem bound (m d : ℕ) :
    ‖((s.plan.fit m d).layout 0 ∅).product η r.fit.one r.upper‖ ≤
      (s.plan.layout 0 ∅).cost η.val :=
  ((s.plan.fit m d).layout 0 ∅).norm_product_le η _ _

theorem fades (m : ℕ) (hp : 0 < p) {v : ℕ → Values n (Mass F q)}
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun d => s.sampleAt b m p d (v d)) atTop (𝓝 0) :=
  scan_fade (s.bound (r := r) m) _ s.dual hv (s.columns b hp)

include a hr

theorem annihilate (m p d : ℕ) (v : Values n (Mass F q))
    (hv : ∀ Z, Book.Remote F Z → pair (P Z) v = 0) :
    s.sampleAt b m p d v = 0 := by
  rw [s.sampleAt_eq,(s.plan.fit m d).annihilate a hr r.fit.one _ v hv,map_zero]

theorem converges (hp : 0 < p) (v : Values n (Mass F q))
    (hv : Tendsto (fun d => s.adjusted b (pair (P (exteriorWord
      (s.plan.rounded m d) s.c (orbitUnit F s.j))) v)) atTop (𝓝 (s.adjusted b (pair (P O) v)))) :
    Tendsto (fun d => s.sampleAt b m p d v) atTop (𝓝 (s.observer b v)) := by
  have hu := s.columns b hp
  have hv' : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have he := (vary_read (s.bound (r := r) m) (P empty) s.dual (cons_limit hv' hu)).add hv
  rw [zero_add] at he
  rw [s.observe]
  refine he.congr (fun d => ?_)
  rw [s.sampleAt_eq]
  have hv₀ := congrArg s.dual ((s.plan.fit m d).pure a hr r b.placement s.c v (b.gain s.j))
  refine (congrArg (fun z => _ - z + _) hv₀).trans ?_
  exact sub_add_cancel _ _

end Sight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
