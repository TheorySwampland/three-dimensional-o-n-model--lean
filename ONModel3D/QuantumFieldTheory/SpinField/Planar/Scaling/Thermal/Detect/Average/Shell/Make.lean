module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Settle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Make
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Bridge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Assemble a public mark on the actual finite sample, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ} [Coupling β]

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Budget.Trial.Magnetic (old)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C : ℝ}
    {a : Budget.Plan.Reserve α J} {i : Fin n} {A : Finset Magnetic.Tag} {u : Fin n → ℝ}

namespace Draw
open Scaling.Equator.Window.Ramp.Shell.Draw

variable {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw β g hδ i ν a C p q s)

theorem inside (ha : Budget.Plan.Grid.Inside w.W A) : ∀ j ∈ A, j.2.1 ⊆ g.center i :=
  fun j hj => (ha j hj).trans w.center

def plan (hν : Row β ν) (hb : 0 < B) (hM : 0 < M)
    (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) :
    w.t.MagneticPrice w.U w.W (fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H (Problem.μ β g) (boxSum ν B)) (Magnetic.old (truth g.P))
        (Magnetic.old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A))
      (Budget.Plan.Pulse.allowance w.t.C (Budget.Plan.Pulse.order w.t.σ) / Ramp.ratio g.R w.j ^ 4)
      (24*M*C^2 * (Problem.info β g) (boxSum ν B) i.val u) := by
  have he : Budget.Plan.Pulse.payment (Problem.μ β g) (boxSum ν B) g.J g.P (g.record i u) = fun A => ∫ t in Set.Icc (0:ℝ) 1,
      cmi (Magnetic.H (Problem.μ β g) (boxSum ν B)) (Magnetic.old (truth g.P))
        (Magnetic.old (g.seen (i.val+1) (Function.update u i t))) (Magnetic.fresh A) := by
    funext A
    simp only [Budget.Plan.Pulse.payment,g.record_eq]
  rw [← he]
  have hi := (Problem.info_nonneg (β := β) g) (boxSum ν B) hb hδ i u
  refine Budget.Plan.Pulse.height w.t w.U ((Problem.resamples (β := β) g) hb) (boxSum ν B) g.P_local g.jin (g.record i u)
    ?_ w.room (Budget.Plan.Pulse.domination hν g.σ (w.room.trans g.contains)) (by positivity) ?_ ?_
    (fun _ ha => (w.control hν hb hM hu ha).1) (fun _ ha => (w.control hν hb hM hu ha).2)
  · intro t _ d hd
    exact g.seen_local _ _ (mem_image_of_mem (Sum.elim id Prod.fst) (mem_toRight.mp hd))
  · exact fun ω b _ hi => w.t.covers_all (g.coreGap hδ i) w.width hi ω b
  · intro L hL
    simp only [g.record_eq]
    exact Budget.Plan.Measurable.integrable_cmi (β := β) g (boxSum ν B) hb hδ i hu (w.inside hL)

end Draw

end

section

variable {β : ℝ} [Coupling β]

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian Filter
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C K κ : ℝ}
    {a : Budget.Plan.Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ}

namespace Draw
open Scaling.Equator.Window.Ramp.Shell.Draw

variable (w : Draw β g hδ i ν a C p q s)

def trial (u : Fin n → ℝ) (t : ℝ) :=
  w.t.magnetic w.U (Problem.μ β g) (boxSum ν B) g.W g.P (g.seen (i.val+1) (Function.update u i t))

theorem average_trial (hν : Row β ν) (hb : 0 < B)
    (hM : 0 < M) (hm : 1 ≤ m) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (hn : 343 ≤ Ramp.ratio g.R w.j)
    (h₁ : Budget.Plan.Pulse.allowance C (Budget.Plan.Pulse.order (Budget.Plan.Scale.sigma α (Budget.Plan.Scale.step J))) ≤ K) (h₂ : 24*M*C^2 ≤ K)
    (hk : 8*κ ≤ Budget.Plan.Scale.epsilon α) (h₃ : 343*K ≤ (Ramp.ratio g.R w.j)^((1:ℝ)/2))
    (h₄ : 4 * K * Budget.Plan.Grid.magneticConstant α C J ≤ (Ramp.ratio g.R w.j)^(Budget.Plan.Scale.epsilon α/4)) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, w.trial u t) ≤
      ENNReal.ofReal ((m^κ)⁻¹/2) * (Problem.amount β g) (boxSum ν B) i.val u + ENNReal.ofReal (1/m^2) := by
  have hK := le_trans (by positivity : 0 ≤ 24*M*C^2) h₂
  have hi := (Problem.info_nonneg (β := β) g) (boxSum ν B) hb hδ i u
  have hU : w.U ⊆ move g.y (box (2*g.R)) := Budget.Geometry.core_cover ..
  have he : Budget.Plan.Pulse.allowance w.t.C (Budget.Plan.Pulse.order w.t.σ) / Ramp.ratio g.R w.j ^ 4 ≤ K / Ramp.ratio g.R w.j ^ 4 := by
    rw [Budget.Plan.Grid.σ,w.alignment.growth,w.alignment.constant,w.alignment.steps]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have hκ : 8*κ ≤ Budget.Plan.Scale.epsilon w.t.α := by rwa [w.alignment.growth]
  have hr : 4 * K * Budget.Plan.Grid.magneticConstant w.t.α w.t.C w.t.J ≤
      (Ramp.ratio g.R w.j)^(Budget.Plan.Scale.epsilon w.t.α/4) := by
    rwa [w.alignment.growth,w.alignment.constant,w.alignment.steps]
  exact (w.plan hν hb hM hu).shell_panel
    (D := fun t => g.seen (i.val+1) (Function.update u i t)) hU hn hm w.selected_ratio hi hK he
    (mul_le_mul_of_nonneg_right h₂ hi) le_rfl hκ h₃ hr ((Problem.resamples (β := β) g) hb) g.P_local
    (fun _ _ => g.seen_local _ _) w.room
    (fun _ h => Budget.Plan.Measurable.integrable_cmi (β := β) g (boxSum ν B) hb hδ i hu (w.inside h))

end Draw

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Draw

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Draw

section

variable {β : ℝ} [Coupling β]

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian Filter
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C K κ F : ℝ}
    {a : Budget.Plan.Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw β g hδ i ν a C p q s)

theorem replacement_scale (hm : 1 ≤ m) (hk : 0 < κ) (hr : 2 ≤ m^κ) :
    (Ramp.ratio g.R w.j)^(-(2*κ)) ≤ (m^κ)⁻¹ / 2 := by
  have h := zero_lt_one.trans_le hm
  have hn := h.trans_le w.selected_ratio
  rw [Real.rpow_neg hn.le, ← one_div,← one_div,← div_mul_eq_div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  rw [mul_comm (2:ℝ),Real.rpow_mul hn.le,Real.rpow_two,sq]
  have he := Real.rpow_le_rpow h.le w.selected_ratio hk.le
  exact mul_le_mul he (hr.trans he) zero_le_two (by positivity)

theorem substitute (hm : 1 ≤ m) (hk : 0 < κ) (hr : 2 ≤ m^κ)
    (u : Fin n → ℝ) (t : ℝ)
    (hs : let v := Function.update u i t
      w.t.Replaced w.U (Problem.μ β g) (boxSum ν B) g.W g.P (truth g.J ∪ (g.retained i v w.W).read)
        (g.active v w.W) w.W (2*κ)) :
    (∫⁻ ω, gain β g (boxSum ν B) i u t (w.t.A w.U ω) ∂(w.t.law w.U).toMeasure) ≤
      (w.trial u t + ENNReal.ofReal (1 / Ramp.ratio g.R w.j ^ 4)) +
        ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal
          ((Problem.budget β g) (boxSum ν B) i (Function.update u i t) w.W) := by
  have hn := zero_lt_one.trans w.selected.one
  dsimp only [Budget.Plan.Grid.Replaced] at hs
  rw [← g.split_read i (Function.update u i t) w.ring,← (Problem.budget_eq (β := β) g)] at hs
  refine hs.trans ?_
  rw [add_assoc,add_comm (ENNReal.ofReal (1 / Ramp.ratio g.R w.j ^ 4)) _]
  refine add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (w.replacement_scale hm hk hr)) _

def mark (hν : Row β ν) (hb : 0 < B)
    (hM : 0 < M) (hm : 1 ≤ m) (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) (hn : 343 ≤ Ramp.ratio g.R w.j)
    (h₁ : Budget.Plan.Pulse.allowance C (Budget.Plan.Pulse.order (Budget.Plan.Scale.sigma α (Budget.Plan.Scale.step J))) ≤ K) (h₂ : 24*M*C^2 ≤ K)
    (hk : 8*κ ≤ Budget.Plan.Scale.epsilon α) (h₃ : 343*K ≤ (Ramp.ratio g.R w.j)^((1:ℝ)/2))
    (h₄ : 4 * K * Budget.Plan.Grid.magneticConstant α C J ≤ (Ramp.ratio g.R w.j)^(Budget.Plan.Scale.epsilon α/4))
    (hκ : 0 < κ) (hr : 2 ≤ m^κ) (hc : 2 ≤ F)
    (hs : ∀ v ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n), w.t.Replaced w.U (Problem.μ β g) (boxSum ν B) g.W g.P
      (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W (2*κ)) :
    Mark β g hδ ν i u p q 2 F κ (w.t.Ω w.U) where
  ρ := w.t.law w.U
  A := w.t.A w.U
  W := w.W
  center := w.center
  subset := w.t.chosen (g.coreGap hδ i) w.width
  avoids := w.avoids
  magnetic := fun t => w.trial u t + ENNReal.ofReal (1 / Ramp.ratio g.R w.j ^ 4)
  substitute := fun t ht => w.substitute hm hκ hr u t (hs _ (update_mem hu i ht))
  integrate := by
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
    exact Budget.Plan.Grid.shell_extra hm w.selected_ratio hc
      (w.average_trial hν hb hM hm hu hn h₁ h₂ hk h₃ h₄)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Draw
end
