module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Replaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

/-! For either radius unit, the finite plan reduces to comparisons
under the full old panel, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory Scale Grid Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {α C B D E C' γ : ℝ} {J : ℕ} {d : Rate}

theorem finite_of_withheld (h : UniformGrowth α C) (a : Reserve α J)
    (b : Bridge.Calibrated E C' γ) (hc : ∀ (β : ℝ) [Coupling β], FiniteCover β D 3) (hd : 0 ≤ D)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*d.α ≤ tolerance α)
    (hp : 1/(d.p:ℝ) ≤ epsilon α)
    (hB : 1 ≤ B) (hF : 500*(16*Critical.slidingConstant)*Fisher.factor E C' γ*C ≤ B) (l : ℕ)
    (hq : ∀ᶠ N : ℝ in atTop, ∀ (β : ℝ) (ν : State) {n r i : ℕ} {M δ m : ℝ} (g : Problem n M δ m r)
      (t : Grid β ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
      let W := t.W G g.J
      0 < r → (g.R:ℝ) * Thermal.m β ≤ 1 → Range d l M δ m → u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n) → t.Matches a C i →
      1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      (∀ e : Set White.Sample,
        (∫ q in e, max (Centered.increment β (Shell.Problem.μ β g) (NonGaussian.boxSum ν r) g.W g.J G.P W
          (mask (g.panel k u) W) q) 0 ∂White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν r)) ≤
            N^10 * Real.sqrt ((White.law (Shell.Problem.μ β g) (NonGaussian.boxSum ν r)).real e)) →
      1 ≤ B → t.Prepared (16*Critical.slidingConstant) B →
      ∀ Z : ℝ, 0 ≤ Z → 2*Z/NonGaussian.boxSum ν r ≤ 16*Critical.slidingConstant*whitePrice ν t.α g.R t.r →
        (g.panel k u).Fits g.W Z →
        ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z → ∀ q : t.Visit (t.U G g.J),
          q.Withheld W (Shell.Problem.μ β g) (NonGaussian.boxSum ν r) g.W g.J G.P (g.panel k u) (t.panel W s) B) :
    Reserve.finite a C d l := by
  have hf : step J ≤ tolerance α := by
    unfold tolerance separation
    linarith only [hs,hh]
  apply Reserve.finite_of_inductive h a hh hf hκ
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) Critical.slidingConstant_pos.le) (zero_le_one.trans hB) l
  filter_upwards [hq,eventually_ge_atTop (Problem.constant D E C' γ)] with N he hN
  intro β ν n r i M δ m g t G k u hb hmass hr hu hm hw hM hR _ p
  have hν := t.resolution.growth.free
  let _ : Coupling β := ⟨hν.pos,hν.le⟩
  have b := b β ν hν
  obtain ⟨Z,hz,h₀,hy,hprice,ht⟩ := t.masked_cost g G k b (hc β) hd hb hmass hr hu hM
    (by rw [hm.growth]; exact hp) p.large hN
  have hq' := he β ν g t G k u hb hmass hr hu hm hw hM hR ht hB p Z hz hprice h₀
  have hv : t.W G g.J ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans ((Bridge.band_cover G).trans g.core))
  exact t.inductive_finite b hmass g.σ p (by rw [hm.steps,hm.growth]; exact hs)
    (by rw [hm.constant]; exact hF) ((Shell.Problem.resamples (β := β) g) hb) g.contains
    (G.middle_inner.mono_right Geometry.region_middle) hv (t.resolution.growth.free.boxSum_pos r) hz hprice h₀ hy
    (fun s h => hq' s h (hy s h))

end

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics MeasureTheory Scale Grid Shell
open NonGaussian (boxSum)
open LayerBridge.Surface (InRegion inRegion_of_gibbs)
open NonGaussian.Threshold (boxSum_pos)
open Critical (slidingConstant)

variable {ν : State} {α C E C' γ D : ℝ} {J : ℕ} {d : Rate}
    (h : UniformGrowth α C) (a : Reserve α J) (b : Bridge.Calibrated E C' γ)

include h b

theorem finite_of_regular (hc : ∀ (β : ℝ) [Coupling β], FiniteCover β D 3) (hd : 0 ≤ D)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*d.α ≤ tolerance α)
    (hp : 1/(d.p:ℝ) ≤ epsilon α) (l : ℕ) (hr : Plan.Regular α C J (16*Critical.slidingConstant)) :
    Reserve.finite a C d l := by
  let B := max 1 (500*(16*Critical.slidingConstant)*Fisher.factor E C' γ*C)
  apply Reserve.finite_of_withheld h a b hc hd hh hs hκ hp (show 1 ≤ B from le_max_left _ _) (le_max_right _ _) l
  filter_upwards [hr] with N he
  intro β ν n r i M δ m g t G k u W hb hmass _ _ hm hw _ hR hcost hB p Z hz hprice h₀ s _ hy q
  have hv : W ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans ((Bridge.band_cover G).trans g.core))
  have hu : g.J ∪ W ∪ G.P ⊆ g.W := union_subset (union_subset g.jin hv) (g.gap_inside G)
  have ht : Disjoint G.P W := G.middle_inner.mono_right Geometry.region_middle
  obtain ⟨hproj,hstab⟩ := he β ν t G hmass hm.growth hm.constant hm.steps p hw ((Shell.Problem.in_region (β := β) g) hb)
    (Trial.Relay.FreeExterior.finite g.contains g.σ) hu ht (t.resolution.growth.free.boxSum_pos r) hz hprice h₀ hy q
  exact q.finite ((Shell.Problem.in_region (β := β) g) hb) hw hu ht hy.1 (Plan.limited hz h₀ hy hv).2 hproj hstab hB hcost

end

section

variable {β : ℝ} {T : ℕ}

open Filter Finset StatisticalMechanics Scale Grid
open NonGaussian (boxSum)

variable {ν : State} {α C E C' γ κ U : ℝ} {J : ℕ}

theorem shell_of_regular (h : UniformGrowth α C) (a : Reserve α J)
    (b : Bridge.Calibrated E C' γ)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*κ ≤ tolerance α)
    (hU : 0 ≤ U) (hr : Plan.Regular α C J (2*U)) :
    Reserve.shell a C U κ := by
  have hε : 0 < tolerance α/4 := by
    unfold tolerance separation margin
    have := h.pos
    positivity
  obtain ⟨F,hF,hprice⟩ := Bridge.Relative.finite b hε 6
  let B := max 1 (500*(2*U)*F*C)
  apply Reserve.shell_of_withheld h a hh hs hκ hU (show 1 ≤ B from le_max_left _ _) hF
    (le_max_right _ _) hprice
  filter_upwards [hr] with N he
  intro β ν R i c J₀ P S Λ V t G σ X Z Y₀ Y μ W hmass hm hw _ hμ hΛ hV hp hy' hy₀ hy hx _ hz hu
    hcost hB p _ q
  have hv : W ⊆ V := subset_union_right.trans (subset_union_left.trans hV)
  have hd : precision t.α ν R t.r / NonGaussian.boxSum ν R ≤ whitePrice ν t.α R t.r := by
    simpa only [one_mul] using t.precision_bound (F := 1) (r := R) (by rw [one_mul])
  have hu' : 2*Z/X ≤ 2*U * whitePrice ν t.α R t.r := by
    rw [mul_div_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hd hU)) zero_le_two
  obtain ⟨hproj,hstab⟩ := he β ν t G hmass hm.growth hm.constant hm.steps p hw hμ
    (Trial.Relay.FreeExterior.finite hΛ σ) hV hp hx hz hu' hy₀ hy q
  apply q.finite hμ hw hV hp hy.1 (Plan.limited hz hy₀ hy hv).2 hproj hstab hB
  rwa [Grid.Visit.mask_disjoint hy']

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Reserve
end
