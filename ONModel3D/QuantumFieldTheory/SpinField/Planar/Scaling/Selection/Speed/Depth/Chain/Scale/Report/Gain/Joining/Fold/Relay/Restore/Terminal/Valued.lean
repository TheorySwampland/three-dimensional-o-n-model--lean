module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common power law controls the measured, normalized local predictor for either sensor, including its shifted comparison with the true spin. -/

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
    {P : Sensor (A × Tag.Bits) 0 l} {i : Fin 2}

structure Valued (hν : IsFreeBoundaryState betaChi ν) (P : Sensor (A × Tag.Bits) 0 l)
    (D n : ℕ) (q : Spacing) (x : Site) (i : Fin 2) (B η : ℝ) : Prop where
  positive : 0 < mass ν P D
  bound : Test (predict n (raw ν P D i)) B
  cost : Cube.Good n (predict n (raw ν P D i) - predict n (trueLeg hν q x i)) (B*η)

def Estimates (hν : IsFreeBoundaryState betaChi ν) (ψ : RealTest) (e : Tag.Gain)
    (ξ κ K β B : ℝ) (d : ℕ) (U : ℝ) :=
  ∀ {A : Type} [Fintype A] {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l),
    d ≤ l → Chain.Admissible ν ψ e ξ κ P →
    ∀ {r q : Spacing} {n D : ℕ}, U ≤ r.val → Ranges r q l n D K →
      ∀ x ∈ box (10*width l), ∀ i, Valued hν P D n q x i B (r.val^(-β))

theorem estimates (hν : IsFreeBoundaryState betaChi ν) (h : Magnet.Correct ν ψ e ξ κ)
    (hK : 0 < K) :
    ∃ β > (0:ℝ), ∃ B ≥ (1:ℝ), ∃ d ≥ 1, ∃ U, Estimates hν ψ e ξ κ K β B d U := by
  obtain ⟨α,hα,B,hB,d,hd,ht⟩ := Magnet.uniform hν Current.bounded_twist h K
  obtain ⟨α',hα',d',hd',M,hM,H,hH,hs⟩ := Magnet.sensor_lower hν Current.bounded_twist h K hK
  obtain ⟨C,hC,hc⟩ := Cube.cost hν Current.bounded_twist
  obtain ⟨a,T,_,_,hg,_⟩ := h
  obtain ⟨W,hW,hw⟩ := Equator.Window.Ramp.Budget.Trial.Wired.first_of_twist hg Current.bounded_twist
  let β := min (min (α/2) (α'/2)) (1/4)
  have hβ : 0 < β := by unfold β; positivity
  have h₀ : 2*β ≤ α := by
    linarith only [show β ≤ α/2 from (min_le_left ..).trans (min_le_left ..)]
  have h₁ : 2*β ≤ α' := by
    linarith only [show β ≤ α'/2 from (min_le_left ..).trans (min_le_right ..)]
  have h₂ : 4*β ≤ 1 := by linarith only [show β ≤ 1/4 from min_le_right ..]
  let B₀ := max (cap W T K M) (Magnet.budget C B)
  have hB₀ : 1 ≤ Magnet.budget C B := hB.trans (Magnet.budget_le hC hB)
  obtain ⟨U,hU⟩ := eventually_atTop.1 (later hβ (max d d') (max H (Magnet.loss C B)) 2)
  refine ⟨β,hβ,B₀,hB₀.trans (le_max_right ..),max d d',hd.trans (le_max_left ..),U,?_⟩
  intro A _ l P hl hp r q n D hu hr x hx i
  obtain ⟨hr₀,hr₁,hr₂,hr₃⟩ := hU r.val hu
  obtain ⟨hl₀,hl₁⟩ := max_le_iff.mp hl
  obtain ⟨hn,hx'⟩ := smaller hr₂ hr₁ hr.wide
  have hn' : 2 ≤ n := by have := width_pos l; omega
  have hl' : l ≤ n-1 := by unfold width at hx'; omega
  obtain ⟨he,he'⟩ := decay hr₀ (by omega : 1 ≤ n) hr.wide hβ h₀ h₂
  have hη : 0 ≤ r.val^(-β) := Real.rpow_nonneg r.property.le _
  have hη' : r.val^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr₀ (neg_nonpos.mpr hβ.le)
  have hh : H * r.val^(-β) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) hη).trans hr₃
  have hh' : Magnet.loss C B * r.val^(-β) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right ..) hη).trans hr₃
  have ht' := ht P hl₀ hp ((Nat.mul_le_mul_right l (le_max_left ..)).trans hn)
    hx' hr.mesh hr.high he he'
  have hh₁ := ht'.restore hc hC hB (by omega) hx' (by omega) hr.left hr.adjacent
    hη hη' hh' (hp.1.vector.continuous _) (hp.1.vector.support _)
    (rfl : mass ν P D = _)
  have hh₂ := hs P hl₁ hp ((Nat.mul_le_mul_right l (le_max_right ..)).trans hn)
    hr.left hr.right (decay hr₀ (by omega) hr.wide hβ h₁ h₂).1 hη' hh
  have hu' := capped hg hK hW hp (hw 0 _ _ (by omega) hl') hl' hn' hr.left hr.right
    hh₁.1 hh₂ i
  refine ⟨hh₁.1,⟨hu'.1,fun σ => (hu'.2 σ).trans (le_max_left ..)⟩,?_⟩
  rw [raw,Magnet.scaled]
  exact (hh₁.2.2 x hx i).2.enlarge (mul_nonneg (zero_le_one.trans hB₀) hη)
    (mul_le_mul_of_nonneg_right (le_max_right ..) hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
