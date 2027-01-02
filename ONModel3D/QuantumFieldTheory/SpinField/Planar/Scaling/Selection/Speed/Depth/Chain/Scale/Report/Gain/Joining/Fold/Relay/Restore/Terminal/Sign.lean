module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Integral
import Mathlib.Tactic.Positivity

/-! The actual mixed parent and child coefficient with the two separate inserted-word roots has positive sign uniformly over all child offsets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Equator.Rigid (axialUnit)
open Equator.Window.Ramp.Budget.Trial.Relay (FirstRate)

variable {A : Type} [Fintype A] {ψ : RealTest} {e : Tag.Gain} {ξ κ W H : ℝ}
    {P : Sensor (A × Tag.Bits) 0 L} {i : Fin 2}

open Recovery.Layer.Band.Tree (combine width_combine one)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Model Measured)
open Survey (axis)

variable {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {E : ℕ}

open WordJet PowerSeries
open Exchange (paired)
open TreeJet.Entry (sample)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Channel (width m) (A × Tag.Bits)} {ζ : ℝ}
local notation "mark" => fun i (z : A × Tag.Bits) => ζ * Tag.mark i z

theorem sign (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior T)
    (hf : Magnet.Correct ν ψ e ξ κ) (hm : 1 < width m) (hζ : 0 < ζ) :
    ∃ L₀ ≥ 1, ∃ D₀ ≥ 1, ∀ L ≥ L₀,
      ∀ {P : Sensor (A × Tag.Bits) 0 L} {Q : Sensor (A × Tag.Bits) 0 (combine m L)},
      Q = (one P m (Meet.Terminal.rule hc)).output →
      ∀ {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {v w : Letters (A × Tag.Bits)},
      Exchange.Reads ν ψ e ξ κ γ Q w → Exchange.Reads ν ψ e ξ κ γ P v →
      ∀ {D E : ℕ}, D₀ ≤ D → width m*D ≤ E → E < width m*(D+1) →
      ∀ {Z : Finset Site} {F : Model (↥Z → A × Tag.Bits)}, Measured P ν F →
      ∀ {u u' : Direction},
        coeff 0 u = (√(Meet.Mixing.mean w (Lag.pairSites D) (Lag.pairTest mark D)))⁻¹ →
        coeff 0 u' = (√(Meet.Mixing.mean v (Lag.pairSites E) (Lag.pairTest mark E)))⁻¹ →
      ∀ x : Site, ‖x‖ ≤ 2*(width m:ℝ) → ∀ (hz : x ∈ Z)
        (ht : TreeJet.Entry.support T (0,{axis D}) ⊆ Z) (i : Fin 2),
        |coeff 0 (paired F (Expense.pointKernel (A × Tag.Bits) ⟨x,hz⟩) (sample T _ ht)
          (fun z => PowerSeries.C (ζ*Tag.mark i z)*u') (fun z => PowerSeries.C (ζ*Tag.mark i (z
            ⟨axis D,mem_singleton_self _⟩))*u)) - 1| ≤ 1/16 := by
  obtain ⟨L₀,hL,R₀,B,hB,β,hβ,h⟩ := calibration hν hf
  obtain ⟨C,hC,hcost⟩ := Cube.cost hν Current.bounded_twist
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have he := ((tendsto_rpow_neg_atTop hβ).comp ht).const_mul (3*(C*B)^2)
  rw [mul_zero] at he
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.1 ((eventually_ge_atTop 409600).and
    ((ht.eventually_ge_atTop R₀).and
      (he.eventually_le_const (by norm_num : (0:ℝ) < 1/16))))
  refine ⟨L₀,hL,D₀,by have := (hD₀ D₀ le_rfl).1; omega,?_⟩
  intro L hl P Q heq γ v w hQ hP D E hD h₁ h₂ Z F hF u u' hu hu' x hx hz hT i
  obtain ⟨hd,hr,hs⟩ := hD₀ D hD
  have hd' : 0 < D := by omega
  have he' : 0 < E := lt_of_lt_of_le hd' ((Nat.le_mul_of_pos_left _ hm.le).trans h₁)
  let r : Spacing := ⟨(D:ℝ),Nat.cast_pos.mpr hd'⟩
  obtain ⟨q,hm',hp,hq⟩ := pair_range (r := r) hd rfl h₁ h₂ L
  have h₃ := h P hl hP.admissible (show R₀ ≤ r.val from hr) hp
  have h₄ := h Q (hl.trans (Nat.le_add_left ..)) hQ.admissible (show R₀ ≤ r.val from hr) hq
  rw [measured_pair hQ hd' ζ] at hu
  rw [measured_pair hP he' ζ] at hu'
  rw [Exchange.Axis.physical hc hP.repeated hQ.repeated heq hF (by omega)
    hζ hu hu' hx hz hT i]
  have ha : 1 ≤ r.val := Nat.one_le_cast.mpr hd'
  exact (mixed hν hcost (zero_le_one.trans hC) (zero_le_one.trans hB)
    (Real.rpow_nonneg r.property.le _) (Real.rpow_le_one_of_one_le_of_nonpos ha
      (neg_nonpos.mpr hβ.le)) hP.admissible hQ.admissible hd h₁ h₂ hm' hp.left hq.left h₃ h₄ hx i).trans hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
