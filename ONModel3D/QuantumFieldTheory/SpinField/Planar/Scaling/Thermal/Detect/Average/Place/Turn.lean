module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Row.Magnetic
import Mathlib.Tactic.Ring

/-! Allocation of the pointwise substitution errors, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Scale
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)

def Quarter (U W : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (d : Rate) : Prop :=
  ∀ s ∈ Set.Icc (0:ℝ) 1,
    (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ (t.panel W s).read)
      (truth (t.A U ω))) ∂(t.law U).toMeasure) ≤
        t.magnetic U μ X V P (D ∪ (t.panel W s).read) +
          ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 4)

variable {t} {μ : State} {X : ℝ} {U W V P : Finset Site} {D : Finset Label} {d : Rate}

theorem Quarter.average_le (h : t.Quarter U W μ X V P D d)
    (hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W))
    (hm : (∫⁻ s in Set.Icc (0:ℝ) 1, t.magnetic U μ X V P (D ∪ (t.panel W s).read)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 4)) :
    t.average U W (fun Y A => cmi (Shell.H μ X V) (truth P) (D ∪ Y.read) (truth A)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W)) / 2) := by
  let z := d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth P) D (truth W))
  have hz : 0 ≤ z / 4 := by
    have hc := d.constant
    have hn := t.size.base
    unfold z
    positivity
  refine (setLIntegral_mono' measurableSet_Icc h).trans ?_
  rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, mul_one]
  refine (add_le_add hm le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add hz hz, show z / 4 + z / 4 = z / 2 by ring]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

section

variable {β : ℝ}

open Filter Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)

variable {ν : State} {α : ℝ} {J : ℕ}

def finiteQuarter (a : Reserve α J) (A : ℝ) (d : Rate) (l : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {n B i : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
    0 < B → (g.R:ℝ) * Thermal.m β ≤ 1 → Range d l M δ m → u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n) → t.Matches a A i →
    1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteTail g G k u d.C d.α →
        t.Quarter (t.U G g.J) (t.W G g.J) (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W G.P (g.seen k u) d

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale UniqueCFT.Entropy

open Trial.Magnetic (old localH)

variable {ν μ : State} {R : ℕ} {N X U₀ B : ℝ} {c : Site} {S J U V P W : Finset Site}
    {D : Finset Label} {d : Rate} (t : Grid β ν R N)

theorem reopen_mass {i : ℕ} (hi : i < t.f) (hmass : (R:ℝ) * Thermal.m β ≤ 1) :
    (t.reopen i:ℝ) * Thermal.m β ≤ 1 :=
  Length.window_mono (Length.in_band t.resolution.growth.free.band)
    ((Plan.Row.reopen_le t hi).trans_eq (Scale.outer_radius t.resolution.inner t.ratio)) hmass

theorem inductive_of_local (hμ : ResamplesWindow β V μ) (hp : Disjoint P W)
    (hB : 0 ≤ B)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ e : ℕ → ℝ,
      (∀ i < t.f, 0 ≤ e i) ∧
      (∀ ω : t.Ω U, ∀ i < t.f, t.Local ω i (t.good ω i)
        (Trial.Magnetic.localH μ X V) (Trial.Magnetic.old (truth P)) (Trial.Magnetic.old (D ∪ (t.panel W s).read)) (e i)) ∧
      ∀ i < t.f, e i ≤ B / N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i)) :
    t.Inductive U W μ X V P D B := by
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  intro s hs
  obtain ⟨e,he,hl,hc⟩ := h s hs
  refine ⟨e,he,hl,fun i hi => (hc i hi).trans (add_le_add ?_ ?_)⟩
  · exact div_le_div_of_nonneg_left hB (pow_pos t.size.base _)
      (pow_le_pow_right₀ t.size.one (by norm_num))
  · exact le_mul_of_one_le_right (mul_nonneg hB (t.whiteCost_nonneg 1024 i))
      (le_add_of_nonneg_right hj)

theorem quarter_of_inductive (g : Gap c R S)
    (hμ : ResamplesWindow β V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (p : t.Prepared U₀ B) (hB : 0 ≤ B)
    (hκ : 4 * d.α ≤ tolerance t.α)
    (h : t.Inductive (t.U g J) (t.W g J) μ X V P D B) :
    t.Quarter (t.U g J) (t.W g J) μ X V P D d := by
  have hu : t.U g J ⊆ move c (box (2*R)) := Geometry.core_cover g J t.w
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  intro s hs
  obtain ⟨e,he,hl,hc⟩ := h s hs
  exact t.replace_le g hμ hw hp (Y := t.panel (t.W g J) s) (Subset.refl _) he hl
    (t.spend_paid hu p.large hj (by norm_num) p.room hB hc (p.failure hu)
      d.constant hκ p.spend)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Visit.Withheld

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Visit.Withheld

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale

open Trial.Substitute (Comparison)

variable {ν : State} {R : ℕ} {N X Z U₀ B E C γ : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ Y : Panel} {σ : SpinConfiguration 2} {t : Grid β ν R N} {q : t.Visit U}

theorem finite (h : q.Withheld W (volumeLaw β Λ 0 σ) X V J P Y₀ Y B)
    (a : Bridge.Calibration β ν E C γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (p : t.Prepared U₀ B)
    (hc : 500 * U₀ * Shell.Fisher.factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow β V (volumeLaw β Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z) (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) :
    q.Restored (volumeLaw β Λ 0 σ) X V J P Y₀ Y
      (B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i)) := by
  obtain ⟨hv,hd⟩ := Plan.limited hz h₀ hy hw
  have he := Trial.Substitute.Comparison.pair_finite a σ hμ hΛ Y₀ Y h.comparison q.positive q.unit
    h.generated hx (by positivity) zero_le_one (p.reopen q.active hprice)
    (t.reopen_mass q.active hmass) hd hv h.inside
    (fun x hx => (h.room x hx).trans (hw.trans hΛ)) h.free
  exact he.weaken (add_le_add le_rfl (p.pair_price q.active q.selected
    (T := q.cut) (Subset.refl _) (by positivity) hprice (Shell.Fisher.factor_pos a).le hc))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Visit.Withheld
end
