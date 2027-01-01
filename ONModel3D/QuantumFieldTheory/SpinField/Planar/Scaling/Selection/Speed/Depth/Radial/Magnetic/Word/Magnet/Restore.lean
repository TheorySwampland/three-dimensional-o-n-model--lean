module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Unit

/-! One observed reference pair normalizes every color at every admissible offset, including the rounded displacement of the second reference spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

open Equator.Rigid (axialUnit axialUnit_exact)
open Critical.Interaction
open Recovery.Letter
variable {Z a P W E T c : ℝ} {i : Fin 2} {l' : ℕ}

open Filter
variable {ψ : RealTest} {e : Tag.Gain} {ξ τ : ℝ} {q : Spacing}

def loss (C B : ℝ) := 3*(C*B)^2

def budget (C B : ℝ) := 2*(2*B + 2*loss C B*B)

theorem budget_le (hc : 1 ≤ C) (hb : 1 ≤ B) : B ≤ budget C B := by
  have h : 0 ≤ loss C B := by unfold loss; positivity
  unfold budget
  linarith only [hb,mul_nonneg h (zero_le_one.trans hb)]

variable {hν : IsFreeBoundaryState betaChi ν}

set_option maxHeartbeats 650000 in
theorem Priced.restore (hc : Cube.Cost ν C) (hC : 1 ≤ C) (hB : 1 ≤ B) (hn : 1 ≤ N)
    (hr : 2*r ≤ N) (hl : l ≤ N) (hd : 16*N ≤ D)
    (ho : axis (meshRadius q) - axis D ∈ box r) (he : 0 ≤ η) (he' : η ≤ 1)
    (hs : loss C B * η ≤ 1/2)
    {Y : Fin 2 → Observable} (h : Priced hν Y q N r l B η)
    (hy : Continuous (Y 0)) (hy' : DependsOn (Y 0) (box l : Set Site))
    (hu : u = pair ν (Y 0) (Y 0) D) :
    0 < u ∧ (√u)⁻¹ ≤ B*((N:ℝ)/l) ∧ ∀ x ∈ box r, ∀ i,
      let y := (axialUnit hν q).val • spinAt x i
      Good N (predict N y) (budget C B) ∧
      Good N ((√u)⁻¹ • predict N (Y i) - predict N y) (budget C B * η) := by
  let Z := (axialUnit hν q).val
  have h₀ (z : Site) (hz : z ∈ box r) :
      Continuous (Z • spinAt z 0) ∧ DependsOn (Z • spinAt z 0) (box N : Set Site) :=
    ⟨continuous_const.smul (continuous_spinAt z 0),fun _ _ e =>
      congrArg (Z * ·) (spinAt_local (Critical.Cut.box_subset (by omega : r ≤ N) hz) 0 e)⟩
  obtain ⟨b,hb,hv,hp⟩ := h.estimate
  have ht := h₀ _ (WallGate.origin_mem r)
  have hw := h₀ _ ho
  have h₁ := hp _ (WallGate.origin_mem r) 0
  have h₂ := hp _ ho 0
  have hB' := zero_le_one.trans hB
  have hm : Ratio (√u) b (loss C B * η) :=
    ratio hν hc hC hn hd hy (hy'.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hl)))
      hu hb ht.1 ht.2 hw.1 hw.2 (axial hν q D) h₁.1 h₂.1 h₁.2 h₂.2 hB' he he' hs
  have hi : (√u)⁻¹ ≤ 2*b⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hm.positive]
    have h₃ := mul_le_mul_of_nonneg_left hm.lower (by positivity : 0 ≤ 2*b⁻¹)
    exact le_trans (le_of_eq (by field_simp : (1:ℝ) = 2*b⁻¹*(b/2))) h₃
  refine ⟨sqrt_pos.mp hm.positive,hi.trans hv,fun x hx i => ?_⟩
  obtain ⟨hx',hf⟩ := hp x hx i
  exact ⟨hx'.enlarge hB' (budget_le hC hB),
    normalized_error hm he hB' hf hx'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
