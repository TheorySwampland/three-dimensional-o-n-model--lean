module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Prism
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Ibp
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Bound

/-! The two pressure inputs and the radius used in each of the four tests.
Only primary words need division by a radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
open MeasureTheory
open Five.Change (Moment)

def tiltSize (t : ℝ) := t ^ (1.4995 : ℝ)
def multiplier (t : ℝ) := t ^ (0.000175 : ℝ)
def floorSize (t : ℝ) := t ^ (0.52 : ℝ)

def divisor (G : Graph N V E) (p k : Bool) (t : ℝ) (x : Snapshot N V E) (i : Side E) : ℝ :=
  if k then 1 else max (Velocity.radius G p true x i) (floorSize t)

variable [Fintype E]

def square (G : Graph N V E) (s t : ℝ) (p k : Bool)
    (b : Profile N V E → Side E → ℝ) (x : Snapshot N V E) : ℝ :=
  ∑ i, (divisor G p k t x i * b (View.record G s x) i) ^ 2

variable [Fintype V] [DecidableEq V] [DecidableEq E]

def Ready (G : Graph N V E) (t C : ℝ) : Prop :=
  Pressure G 1 24 (2 / 1.6173) C (t ^ (1.6173 : ℝ)) ∧
    Pressure G 2 48 (2 / 1.2629) C (t ^ (1.2629 : ℝ))

open Filter
open Large (side prismMap action)
open scoped Topology

theorem eventually_ready {β : ℝ} {a b : Fin N}
    (hN : 8 ≤ N.val) (hβ : 0 < β) (hp : Four.PressureBound β a b) (hab : a ≠ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      ∀ {E : Type} [Fintype E] [DecidableEq E] (G : Graph N (Five.Prism.Site (side n) (side j)) E),
        G.β = β → G.H = action β (prismMap (side n) (side j)) → Ready G t C := by
  obtain ⟨C, hC, h⟩ := on_prism (d := 2 / 1.6173) (e := 2 / 1.2629) hN hβ hp hab
    (by norm_num) (by norm_num [Four.r]) (by norm_num)
    (by norm_num [Four.harmonic, Four.eta, Four.alpha, Four.Q]) 48
  have hr (a : ℝ) (ha : 0 < a) : Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Five.Schedule.pow_zero ha,
      eventually_mem_nhdsWithin.mono fun _ ht => Real.rpow_pos_of_pos ht.out a⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [(hr 1.6173 (by norm_num)).eventually h, (hr 1.2629 (by norm_num)).eventually h]
    with t ht ht'
  filter_upwards [ht, ht'] with j hj hj'
  filter_upwards [hj, hj'] with n hn hn' E _ _ G hβ' hH
  exact ⟨Pressure.restrict (m := 48) (hn G hβ' hH).1 (by decide), (hn' G hβ' hH).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
