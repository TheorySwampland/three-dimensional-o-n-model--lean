module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Pure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Insert
import Mathlib.Tactic.Linarith

/-! A single point in each satellite slot recovers an ordinary exterior observation for any central graph jet. -/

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

open Slot (point)
open Full (Chart testAt)
open Placement (empty)
variable {γ : ℝ} {P : Probes n F q} {R : Family → Jet ℂ n}
    (g : Chart η P R) (hr : Initial.Place.Invariant F R)
    (h : Plan F q x j l) (r : Room F q η γ)
    (p : Slot.Placement F q) (c : Fin k → Fin 2)
local notation "E" => exteriorWord x c (orbitUnit F j)
local notation "L₀" => h.layout 0 ∅
local notation "Y₀" => Slot.point η ∘ r.centerLeg p ∘ c

include g hr

theorem Plan.point (v : Mass F q) :
    testAt (P empty) ((L₀).product η r.fit.one r.upper (Fin.cons v Y₀)) =
      testAt (P E) v := by
  have hn := Full.rows g empty L₀ r.fit.one r.upper (Fin.cons 0 Y₀) 0
  have he (t : Mass F q) : Function.update (Fin.cons 0 Y₀ : Fin (k+1) → Mass F q) 0 t =
      Fin.cons t Y₀ := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.update_self]; rfl
    | succ i => rw [Function.update_of_ne i.succ_ne_zero]; rfl
  rw [← he v]
  refine congrFun (hn.ext (Full.normal_test (g.normal E)) (Full.points F q η) (fun z => ?_)) v
  have he' : Fin.cons (Slot.point η z) Y₀ =
      fun i => Slot.point η ((Fin.cons z (r.centerLeg p ∘ c) : Fin (k+1) → Slot.Local F q) i) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hO := h.spread.remote r p c
  rw [Function.comp_apply,he,he',Layout.product_point,g.point_eq,g.point_eq,Full.empty_join]
  exact (hr _ _ _ ⟨hO.join r.fit r.upper z.property,
    Slot.tuned_join F hO.tuned z.property.2.1⟩ ⟨(Layout.valid ..).1,(Layout.valid ..).2.1⟩
      (h.nodes r p c z)).symm

theorem Plan.pure (v : Values n (Mass F q)) (a : Jet ℂ n) :
    pair (P empty) (multiply n ((L₀).product η r.fit.one r.upper)
      (Fin.cons v (fun i => Power.pure a (Y₀ i)))) =
      a^k * pair (P E) v := by
  rw [pure_tail,Full.pair_sum]
  exact congrArg (a^k * ·) (sum_congr rfl fun j _ =>
    congrArg (· * basis n j) (h.point g hr r p c (v j)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
