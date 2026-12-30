module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! One finite grid for a pair of lattice radii, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory Scale

/-- A stopped grid in the row at temperature b. The field β is the
clearance exponent, as on the critical lattice. -/
structure Grid (b : ℝ) (ν : State) (R : ℕ) (N : ℝ) where
  α : ℝ
  C : ℝ
  β : ℝ
  J : ℕ
  f : ℕ
  r : ℕ
  resolution : Scale.Resolution b ν α C N (step J) r
  stop : Stop α J (Q ν r N) (D ν r N) f
  ratio : (R:ℝ)/r = N
  pos : 0 < β
  tiny : 4*β ≤ gap α
  large : 8 ≤ N^β
  clearance : 16464 * (J:ℝ) ≤ N^(sigma α (step J) / 2)

variable {ν : State} {R r J : ℕ} {N α ρ C x : ℝ}

/-- The threshold on N is common to all rows. -/
theorem grids (ha : 0 < α) (hb : 0 < ρ) (ht : 4*ρ ≤ gap α)
    (hh : 0 < step J) (hf : step J ≤ epsilon α) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) (R r : ℕ), Scale.Growth β ν α C R →
      1 ≤ r → (R:ℝ)/r = N →
      ∃ t : Grid β ν R N, t.α = α ∧ t.C = C ∧ t.β = ρ ∧ t.J = J ∧ t.r = r := by
  filter_upwards [Scale.Growth.eventual_resolution ha hh hf C,
    (tendsto_rpow_atTop hb).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (half_pos (sigma_pos ha hh))).eventually_ge_atTop
      (16464 * (J:ℝ))] with N he hl hc β ν R r a hr hn
  have he' := he β ν r (by rwa [Scale.outer_radius hr hn]) hr
  obtain ⟨f,hs⟩ := he'.profile.stop
  exact ⟨⟨α,C,ρ,J,f,r,he',hs,hn,hb,ht,hl,hc⟩,rfl,rfl,rfl,rfl,rfl⟩

namespace Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid

variable (t : Grid β ν R N)

def δ := d t.α (D ν t.r N)
def σ := sigma t.α (step t.J)
def height (i : ℕ) := (i:ℝ) * step t.J
def layers := (range t.f).image fun i => t.height i + step t.J

theorem size : Geometry.Size R t.r N t.δ t.β := by
  have hf := t.resolution.growth
  have h := t.tiny
  unfold gap at h
  exact ⟨t.resolution.inner,t.ratio,t.resolution.large.le,t.stop.d_bound.1,
    t.stop.d_bound.2.trans (sub_le_self _ (by linarith only [hf.pos])),
    t.pos,by linarith only [h,hf.small],t.large⟩

theorem layer_mem {i : ℕ} (hi : i < t.f) : t.height i + step t.J ∈ t.layers :=
  mem_image_of_mem _ (mem_range.mpr hi)

theorem layer_bound (x : ℝ) (hx : x ∈ t.layers) :
    x ∈ Set.Icc t.σ (1-4*t.β) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hu⟩ := t.stop.active (mem_range.mp hi)
  refine ⟨?_,hu.trans (t.stop.upper.trans (sub_le_sub_left t.tiny _))⟩
  unfold σ height
  linarith only [hl,t.resolution.reserve,t.resolution.narrow]

theorem height_le_one {i : ℕ} (hi : i ≤ t.f) : t.height i ≤ 1 := by
  have h : t.height i ≤ t.f * step t.J :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) t.resolution.width.le
  linarith only [h,t.stop.upper,t.tiny,t.pos]

theorem layer_card : t.layers.card ≤ t.J := by
  exact card_image_le.trans ((card_range t.f).trans_le t.stop.index)

include t in
theorem outer : 1 ≤ R :=
  (Nat.mul_pos t.size.positive t.size.side_pos).trans_le t.size.block_le

def w := Geometry.padding R N t.β
def k := Geometry.side N t.δ
def V (U : Finset Site) := Geometry.allowed U t.r N t.σ t.layers
def B (U : Finset Site) := Geometry.blocks t.r t.k U

abbrev Ω (U : Finset Site) := Geometry.Sample t.k (t.B U)

def law (U : Finset Site) : ProbabilityMeasure (t.Ω U) :=
  Geometry.law t.size.side_pos (t.B U)

def A (U : Finset Site) : t.Ω U → Finset Site := Geometry.observed t.r (t.V U)

theorem loss {U : Finset Site} {c : Site} (hu : U ⊆ move c (box (2*R))) :
    ((U \ t.V U).card : ℝ) ≤ R^3 * N^(-(t.σ/2)) := by
  refine Geometry.allowed_loss t.size.positive t.size.one t.size.exact_radius.ge
    t.resolution.reserve.le (fun x hx => ?_) hu ?_
  · exact ⟨(t.layer_bound x hx).1,(t.layer_bound x hx).2.trans
      (sub_le_self _ (by linarith [t.pos]))⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr t.layer_card) (by norm_num))
      t.clearance

end Grid

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ} {T : ℕ}

open Finset MeasureTheory Scale
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {U W : Finset Site} {p : ℕ}

def panel (W : Finset Site) (s : ℝ) : Panel :=
  ⟨W,fun _ => (1+s) * precision t.α ν R t.r⟩

theorem precision_le : precision t.α ν R t.r ≤ N := by
  have hn := t.resolution.large.trans_eq t.ratio.symm
  rw [Scale.precision_eq t.resolution.growth.free t.α t.resolution.inner hn,t.ratio]
  exact Real.rpow_le_self_of_one_le t.size.one t.stop.m_bound.2

theorem fits (hp : 2 ≤ p) (hn : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (t.panel W s).Fits W (N^p) := by
  have h := Scale.precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  have hj : 0 ≤ 1+s := add_nonneg zero_le_one hs.1
  refine ⟨Subset.refl _,fun _ _ => ⟨mul_nonneg hj h.le,?_⟩⟩
  refine (mul_le_mul (by linarith [hs.2] : 1+s ≤ N) t.precision_le h.le t.size.base.le).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ t.size.one hp

def average (U W : Finset Site) (F : Panel → Finset Site → ℝ) :=
  ∫⁻ s in Set.Icc (0:ℝ) 1, ∫⁻ ω, ENNReal.ofReal (F (t.panel W s) (t.A U ω))
    ∂(t.law U).toMeasure

theorem select (hp : 2 ≤ p) (hn : 2 ≤ N) (F : Panel → Finset Site → ℝ)
    (hf : ∀ (Y : Panel) (ω : t.Ω U), 0 ≤ F Y (t.A U ω)) {z : ℝ} (hz : 0 < z)
    (h : t.average U W F ≤ ENNReal.ofReal (z/2)) :
    ∃ Y : Panel, Y.Fits W (N^p) ∧
      (∫ ω, F Y (t.A U ω) ∂(t.law U).toMeasure) ≤ z := by
  by_contra! he
  have ha : (∫⁻ _s in Set.Icc (0:ℝ) 1, ENNReal.ofReal z) ≤ t.average U W F := by
    refine setLIntegral_mono' measurableSet_Icc (fun s hs => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (ae_of_all _ (hf (t.panel W s)))]
    exact ENNReal.ofReal_le_ofReal (he _ (t.fits hp hn hs)).le
  rw [setLIntegral_const,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one] at ha
  exact (ENNReal.ofReal_lt_ofReal_iff hz).mpr (half_lt_self hz) |>.not_ge (ha.trans h)

end

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics MeasureTheory Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

theorem shell_unit : 1 ≤ N^(tolerance t.α/4) := by
  apply Real.one_le_rpow t.size.one
  unfold tolerance separation margin
  positivity

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
