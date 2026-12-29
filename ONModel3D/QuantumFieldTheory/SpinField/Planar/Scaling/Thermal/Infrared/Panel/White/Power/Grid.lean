module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # A common trial grid for capped rows

Fix the real mesh and the public spacing exponent first. The lower
threshold on N then works for every row and every pair of radii
with the stated ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power

open Filter Finset StatisticalMechanics MeasureTheory
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale

structure Grid (ν : State) (R : ℕ) (N : ℝ) where
  α : ℝ
  C : ℝ
  β : ℝ
  J : ℕ
  f : ℕ
  r : ℕ
  resolution : Resolution ν α C N (step J) r R
  stop : Scale.Stop α J (Q ν r N) (D ν r N) f
  ratio : (R:ℝ)/r = N
  pos : 0 < β
  tiny : 4*β ≤ gap α
  large : 8 ≤ N^β
  clearance : 16464 * (J:ℝ) ≤ N^(sigma α (step J) / 2)

variable {ν : State} {R r J : ℕ} {N α β x : ℝ}

theorem grids (hh : 0 < step J) (hf : step J ≤ epsilon α) (hα : 0 < α)
    (hb : 0 < β) (ht : 4*β ≤ gap α) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ R r : ℕ, ∀ ν : State, Row ν α C R → 1 ≤ r → (R:ℝ)/r = N →
      ∃ t : Grid ν R N, t.α = α ∧ t.C = C ∧ t.β = β ∧ t.J = J ∧ t.r = r := by
  filter_upwards [eventual_resolution hh hf hα C,
    (tendsto_rpow_atTop hb).eventually_ge_atTop 8,
    (tendsto_rpow_atTop (half_pos (sigma_pos hα hh))).eventually_ge_atTop
      (16464 * (J:ℝ))] with N he hl hc R r ν a hr hn
  have hr' := he R r ν a hr hn
  obtain ⟨f,hs⟩ := hr'.profile.stop
  exact ⟨⟨α,C,β,J,f,r,hr',hs,hn,hb,ht,hl,hc⟩,rfl,rfl,rfl,rfl,rfl⟩

namespace Grid

variable (t : Grid ν R N)

def δ := Scale.d t.α (D ν t.r N)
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

theorem layer_card : t.layers.card ≤ t.J := by
  exact card_image_le.trans ((card_range t.f).trans_le t.stop.index)

theorem last : t.height t.f ≤ 1-4*t.β :=
  t.stop.upper.trans (sub_le_sub_left t.tiny _)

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power
end
