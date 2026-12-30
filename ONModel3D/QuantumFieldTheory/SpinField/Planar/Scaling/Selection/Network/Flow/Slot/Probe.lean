module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Shells
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local point leg and the two observations used to normalize its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open QFTInfra.Foundation (Point)
open Filter
open scoped Topology

namespace Room

variable {κ : Type} {F : Frame κ} {u γ Δ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "X" => Table.Map F.Tone

/-- A leg at the origin in the same unit as the inner templates. -/
def centerLeg (c : Fin 2) : Local F u :=
  ⟨leaf ((0,F.ends.unit),c),fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim,
    fun _ => by
      obtain ⟨m,hm⟩ := p.lattice
      exact tuned_of_power F hm,
    fun _ => by
      change ‖(0 : Point 2)‖ + F.protect * F.ends.unit.val < u
      rw [norm_zero,zero_add]
      linarith only [h.fit.tiny,h.lower]⟩

/-- Normalize this point by removing its radius factor at the current
magnetic dimension. -/
def phi (c : Fin 2) (x : X) : Mass F u :=
  F.ends.unit.val^(-dimension o η x) • point η (h.centerLeg p c)

theorem phi_analytic (hg : Gauge o η Δ) (c : Fin 2) :
    AnalyticAt ℝ (h.phi p o c) (F.slice o η.width) := by
  have hu : AnalyticAt ℝ (fun x => F.ends.unit.val^(-dimension o η x)) (F.slice o η.width) := by
    simp only [Real.rpow_def_of_pos F.ends.unit.property]
    have hc : AnalyticAt ℝ (fun _ : X => Real.log F.ends.unit.val) (F.slice o η.width) :=
      analyticAt_const
    exact (hc.mul hg.dimension_analytic.neg).rexp'
  exact hu.smul (show AnalyticAt ℝ (fun _ : X => point η (h.centerLeg p c))
    (F.slice o η.width) from analyticAt_const)

def far (F : Frame κ) (k : ℕ) (c : Fin 2) : Family :=
  leaf ((Pi.single 0 (F.ratio.val^k),Frame.unit.2),c)

def probe (k : ℕ) (c : Fin 2) (x : X) : Mass F u →L[ℝ] ℝ :=
  pairing h.fit.one h.upper η (far F k c) o x

theorem probe_analytic (k : ℕ) (c : Fin 2) (x : X) :
    AnalyticAt ℝ (h.probe o k c) x := pairing_analytic h.fit.one h.upper η _ o x

theorem probe_phi (k : ℕ) (c : Fin 2) (x : X) :
    h.probe o k c x (h.phi p o c x) =
      F.ends.unit.val^(-dimension o η x) * value F.cost F.period_pos (F.put o η.width x)
        η.width (join (far F k c) (h.centerLeg p c).val) := by
  rw [probe,phi,map_smul,smul_eq_mul,pairing_point]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

/-- The scalar coefficient of the first magnetic level. -/
def first (k : ℕ) (x : X) : (Fin 2 → Mass F u) →L[ℝ] ℝ :=
  (factor o η x ^ (2*k) / 2) • ∑ c : Fin 2,
    (h.probe o k c x).comp ((1 - h.residual p o 0 x).comp (ContinuousLinearMap.proj c))

theorem first_apply (k : ℕ) (x : X) (I : Fin 2 → Mass F u) :
    h.first p o k x I = (factor o η x ^ (2*k) / 2) *
      ∑ c, h.probe o k c x (I c - h.residual p o 0 x (I c)) := by
  rw [first,_root_.smul_apply,_root_.sum_apply]
  rfl

theorem first_formula (hg : Gauge o η Δ) (k : ℕ) :
    ∀ᶠ x in 𝓝 (F.slice o η.width), ∀ I : Fin 2 → Mass F u,
      h.first p o k x I = ((F.ratio.val^k)^(2 * dimension o η x) / 2) *
        ∑ c, h.probe o k c x (I c - h.residual p o 0 x (I c)) := by
  filter_upwards [hg.power] with x hx I
  have hb : 0 ≤ F.ratio.val := F.ratio.property.le
  rw [first_apply,← hx,← Real.rpow_natCast _ (2*k),← Real.rpow_natCast _ k,
    ← Real.rpow_mul hb,← Real.rpow_mul hb,Nat.cast_mul,Nat.cast_ofNat,
    show dimension o η x * (2 * k) = k * (2 * dimension o η x) by ring]

theorem first_analytic (hg : Gauge o η Δ)
    (hu : IsUnit (denominator F γ (ladders o η (F.slice o η.width)))) (k : ℕ) :
    AnalyticAt ℝ (h.first p o k) (F.slice o η.width) := by
  have hb : AnalyticAt ℝ (fun x => factor o η x^(2*k) / 2) (F.slice o η.width) :=
    (hg.analytic.pow (2*k)).div_const (c := 2)
  refine hb.smul (Finset.analyticAt_fun_sum _ fun c _ => ?_)
  exact analytic_comp (h.probe_analytic o k c _)
    (analytic_comp (analyticAt_const.sub (h.residual_analytic p o hu 0)) analyticAt_const)

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
