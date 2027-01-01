module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
import Mathlib.Tactic.Linarith

/-! For normal exterior tests convergence on individual diagrams and a uniform bound on unit inputs imply convergence on arbitrary jets of graph measures. -/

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

open Full (Normal tests testAt)
open Module

theorem bounded_points {u : ℕ → Mass F q → ℝ} {g : Mass F q → ℝ}
    (hu : ∀ i, Initial.Tested (u i)) (hg : Initial.Tested g)
    (hb : ∃ C ≥ (0:ℝ), ∀ i v, ‖v‖ ≤ 1 → ‖u i v‖ ≤ C)
    (ht : ∀ x : Slot.Local F q, Tendsto (fun i => u i (Slot.point η x))
      atTop (𝓝 (g (Slot.point η x)))) (v : Mass F q) :
    Tendsto (fun i => u i v) atTop (𝓝 (g v)) := by
  choose A hA using hu
  obtain ⟨B,hB⟩ := hg
  obtain ⟨C,hC,hc⟩ := hb
  simp_rw [hA,hB] at ht ⊢
  refine N.bounded_convergence v (C := C) (fun i => (Table.norm_le hC).mpr (fun x => ?_))
    (fun x => ?_)
  · have he := hc i (N.dirac x) (N.norm_dirac_le _)
    rwa [hA,N.eval_dirac] at he
  have he := (ht x).const_mul (Slot.price F η.val x.val)⁻¹
  simpa only [Slot.point,map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac,
    inv_mul_cancel_left₀ (Slot.price_pos F η.val x.val).ne'] using he

theorem bounded_tests {U : ℕ → Values n (Mass F q →L[ℝ] ℝ)}
    {T : Values n (Mass F q →L[ℝ] ℝ)}
    (hu : ∀ i, Full.Normal (Full.tests F q) (testAt (U i)))
    (hg : Full.Normal (Full.tests F q) (testAt T))
    (hb : ∀ L : Dual ℝ (Jet ℂ n), ∃ C ≥ (0:ℝ), ∀ i v, ‖v‖ ≤ 1 →
      ‖L (testAt (U i) v)‖ ≤ C)
    (ht : ∀ x : Slot.Local F q, ∀ L : Dual ℝ (Jet ℂ n),
      Tendsto (fun i => L (testAt (U i) (Slot.point η x))) atTop
        (𝓝 (L (testAt T (Slot.point η x))))) (v : Values n (Mass F q))
    (L : Dual ℝ (Jet ℂ n)) :
    Tendsto (fun i => L (pair (U i) v)) atTop (𝓝 (L (pair T v))) := by
  simp only [Full.pair_sum,map_sum]
  refine tendsto_finsetSum univ fun j _ => ?_
  let R := L.comp (LinearMap.mulRight ℝ (basis n j))
  have he {A : Values n (Mass F q →L[ℝ] ℝ)}
      (hA : Full.Normal (Full.tests F q) (testAt A)) :
      Initial.Tested (fun x => R (testAt A x)) := by
    obtain ⟨a,ha,h⟩ := hA R
    rw [funext h]
    exact ha
  exact bounded_points (η := η) (fun i => he (hu i)) (he hg)
    (hb R) (fun x => ht x R) (v j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
