module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Finite

/-! The support of every potential tag lies in the same region as the
selected sample, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ} {T : ℕ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Scale
open NonGaussian (boxSum)
open scoped ENNReal

variable {ν μ : State} {R : ℕ} {N X : ℝ} {S J V : Finset Site}
    {c : Site} {D : Finset Label} {d : Rate} (t : Grid β ν R N) (g : Gap c R S)

theorem paid_average (hx : 0 < X) (hc : X ≤ NonGaussian.boxSum ν R)
    (hμ : ResamplesWindow β V μ) (hp : g.P ⊆ V)
    (hv : t.W g J ⊆ V) (hd : sites D ⊆ V)
    (hm : ∀ j : Trial.Magnetic.Tag, j.2.1 ⊆ t.W g J → ∀ k, Pulse.error μ j k ≤ Pulse.error ν j k)
    (hw : 1/g.width ≤ N^t.β) (hn : 343 ≤ N) (hκ : 4*d.α ≤ tolerance t.α)
    (hroom : 4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (h : t.Quarter (t.U g J) (t.W g J) μ X V g.P D d) :
    t.average (t.U g J) (t.W g J)
      (fun Y A => cmi (Shell.H μ X V) (truth g.P) (D ∪ Y.read) (truth A)) ≤
      ENNReal.ofReal (d.C / (N^d.α)^2 * (1 + cmi (Shell.H μ X V) (truth g.P) D
        (truth (t.W g J))) / 2) := by
  have hs : Disjoint g.P (t.W g J) := g.middle_inner.mono_right Geometry.region_middle
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth g.P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hs)
  let p := t.fisherPrice (t.U g J) hx hc hμ hp hv hd hs hm
    (fun ω b _ hi => t.covers_all g hw hi ω b)
  have hb : 12 ≤ panelConstant t.α t.C t.J := le_add_of_nonneg_right (abs_nonneg _)
  have he : Pulse.allowance t.C (Pulse.order t.σ) ≤ panelConstant t.α t.C t.J :=
    (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
  have hi (s : ℝ) : sites (D ∪ (t.panel (t.W g J) s).read) ⊆ V := by
    rw [sites_union,sites_read]
    exact union_subset hd hv
  refine h.average_le hj (MagneticPrice.paid_panel (D := fun s => D ∪ (t.panel (t.W g J) s).read)
    p (Geometry.core_cover g J t.w) hn hj ((by norm_num : (0:ℝ) ≤ 12).trans hb)
    (div_le_div_of_nonneg_right he (by positivity)) ?_ d.constant hκ hroom hμ hp
    (fun s _ => hi s) hv (t.fisher_integrable X hμ hp hv hd))
  exact mul_le_mul hb (le_add_of_nonneg_left zero_le_one) hj
    ((by norm_num : (0:ℝ) ≤ 12).trans hb)

end

section

variable {β : ℝ} {T : ℕ}

open Finset StatisticalMechanics Scale Shell
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono)

variable {ν : State} {n B : ℕ} {M δ m N : ℝ} {d : Rate} (g : Problem n M δ m B)
    (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ)

theorem finiteEstimate_of_quarter (hb : 0 < B) (hw : 1/G.width ≤ N^t.β) (hn : 343 ≤ N)
    (hκ : 4*d.α ≤ tolerance t.α)
    (hroom : 4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4))
    (h : t.finiteTail g G k u d.C d.α →
      t.Quarter (t.U G g.J) (t.W G g.J) (Shell.Problem.μ β g) (NonGaussian.boxSum ν B) g.W G.P (g.seen k u) d) :
    t.finiteEstimate g G k u d.C d.α := by
  intro he
  have ha : ball g.y g.R G.b ⊆ g.W :=
    (ball_mono G.two).trans ((subset_neighborhood _).trans (g.interior hb))
  have hp : G.P ⊆ g.W := G.inside.trans ((ball_mono G.lt.le).trans ha)
  have hv : t.W G g.J ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans (sdiff_subset.trans ha))
  have hν := t.resolution.growth.free
  exact t.paid_average G (hν.boxSum_pos B) (hν.boxSum_mono g.unit_le)
    ((Shell.Problem.resamples (β := β) g) hb) hp hv (g.seen_local k u) (Pulse.domination hν g.σ (hv.trans g.contains))
    hw hn hκ hroom (h he)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

section

variable {β : ℝ} {T : ℕ}

open Filter Scale Grid

variable {ν : State} {α C : ℝ} {J : ℕ} {d : Rate}

private theorem room_for_panel (h : UniformGrowth α C) (a : Reserve α J)
    (hκ : 4 * d.α ≤ tolerance α) :
    ∀ᶠ N : ℝ in atTop, ∀ {β : ℝ} {ν : State} {R i : ℕ} (t : Grid β ν R N), t.Matches a C i →
      343 ≤ N ∧ 4 * d.α ≤ tolerance t.α ∧
        4 * panelConstant t.α t.C t.J * magneticConstant t.α t.C t.J ≤ N^(epsilon t.α/4) := by
  filter_upwards [eventually_ge_atTop 343,
    eventually_magnetic h.pos C (panelConstant α C J) J] with N hn hp β ν R i t hm
  rw [hm.growth,hm.constant,hm.steps]
  exact ⟨hn,hκ,hp⟩

theorem finite_of_quarter (h : UniformGrowth α C) (a : Reserve α J) (hκ : 4 * d.α ≤ tolerance α)
    (l : ℕ) (hs : Reserve.finiteQuarter a C d l) : Reserve.finite a C d l := by
  filter_upwards [room_for_panel h a hκ, hs] with N hp he
  intro β ν n B i M δ m g t G k u hb hmass hr hu hm hw hM hR
  obtain ⟨hn,hk,hroom⟩ := hp t hm
  exact t.finiteEstimate_of_quarter g G k u hb hw hn hk hroom
    (he β ν g t G k u hb hmass hr hu hm hw hM hR)

end

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics Scale Grid Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)

variable {ν : State} {α C U B : ℝ} {J : ℕ} {d : Rate}
    (h : UniformGrowth α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) (hκ : 4*d.α ≤ tolerance α)
    (hU : 0 ≤ U) (hB : 0 ≤ B)

private theorem prepared (d : Rate) (h : UniformGrowth α C) (a : Reserve α J)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) (hU : 0 ≤ U) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {β : ℝ} {ν : State} {R i : ℕ} (t : Grid β ν R N), t.Matches a C i →
      N^(4*d.p) ≤ R → t.Prepared U B := by
  filter_upwards [Grid.eventually_prepared h.pos h.small hh hf C U B hU] with N hp β ν R i t hm hr
  exact hp t hm.growth hm.constant hm.steps
    ((pow_le_pow_right₀ t.size.one (by have := d.degree; omega : 4 ≤ 4*d.p)).trans hr)

include h hh hf hκ hU hB

theorem finite_of_inductive (l : ℕ)
    (hs : ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {n b i : ℕ} {M δ m : ℝ} (g : Problem n M δ m b)
      (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
      0 < b → (g.R:ℝ) * Thermal.m β ≤ 1 → Range d l M δ m → u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n) → t.Matches a C i →
      1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteTail g G k u d.C d.α → t.Prepared U B →
        t.Inductive (t.U G g.J) (t.W G g.J) (Shell.Problem.μ β g) (NonGaussian.boxSum ν b) g.W G.P (g.seen k u) B) :
    Reserve.finite a C d l := by
  apply Reserve.finite_of_quarter h a hκ l
  filter_upwards [prepared d h a hh hf hU B, hs] with N hp he
  intro β ν n b i M δ m g t G k u hb hmass hr hu hm hw hM hR ht
  have p := hp t hm hR
  exact t.quarter_of_inductive G ((Shell.Problem.resamples (β := β) g) hb) hw
    (G.middle_inner.mono_right Geometry.region_middle) p hB (by rw [hm.growth]; exact hκ)
    (he β ν g t G k u hb hmass hr hu hm hw hM hR ht p)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve
end
