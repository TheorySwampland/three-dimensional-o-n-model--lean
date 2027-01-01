module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shrinking aperture may be stopped at any fraction of the radius of
separation. The price is charged in the original background, before summing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (cut_scale cut_smooth cut_compact Edge)
variable {p q v₀ : Point 2} {C J : ℝ}

open Insertion (Pricing Rate expense)
open Equator.Quiet.Profile.Price (Exponential Hole)
variable {P : Pricing F.ν B} {q₀ : Hole} {G : Point 2 → ℝ}

open Rigid.Special.Source.Flux (Stage)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {κ : Primitive.Control} {W : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}
    {T N R q p L₀ C₀ J₀ Z₀ A₀ D₀ H₀ : ℝ} {m n k : ℕ}

variable {E : Engine F B} {y₀ : ℝ}
    {W₁ W₂ V₁ V₂ : Site → ℝ}

open Frame (Shell)
variable {Λ : Shell F.ν B κ} {σ ξ t s δ μ l α G₀ : ℝ}

theorem fraction_small (Λ : Shell ν B κ) : 34*Λ.μ ≤ 1 := by
  have he := Λ.fraction.2
  unfold Shell.δ at he
  linarith only [he]

theorem fraction_le (Λ : Shell ν B κ) : Λ.μ ≤ Shell.δ :=
  Λ.fraction.2

theorem local_radius (hs : s ∈ Ioc (0:ℝ) 1) :
    Shell.δ*s ∈ Ioc (0:ℝ) 1 ∧ 8*(Shell.δ*s) ≤ 1 ∧ Shell.δ*s ≤ s := by
  unfold Shell.δ
  have hh := hs.1
  refine ⟨⟨by positivity,?_⟩,?_,?_⟩ <;> linarith only [hh,hs.2]

theorem transfer_price (hw : F.PairWindow Λ M α ξ l C p L)
    (ha : α ≤ H₀) (hH : 0 < H₀) (hf : uniformFee Λ H₀)
    (hs : s ∈ Ioc (0:ℝ) 1) (hu : l ≤ u) (hu' : u ≤ Λ.μ*s)
    (hj : 1 ≤ J) (hh : 0 ≤ H) (hH' : H ≤ J*s^(-(1/32:ℝ)))
    (hg : PositiveSource f B) (hω : |F.correction (Λ.μ*s) z ω| ≤ J)
    (ho : ∀ y, dist y (F.position z) ≤ 34*(Λ.μ*s) →
      |f y-f (F.position z)| ≤ H*dist y (F.position z)^Λ.σ) :
    Paid (F.region z (Shell.δ*s)) (F.site f) (F.insert u z f ω)
      (priceFactor Λ H₀*J*s^(-(49/16:ℝ))) := by
  obtain ⟨hd,hd',hd''⟩ := local_radius hs
  have hl := hw.ready.positive
  have h₀ := mul_le_mul_of_nonneg_right Λ.fraction.2 hs.1.le
  have hb := h₀.trans hd.2
  have h₁ := hw.ready.extend hu (by linarith only [hu',h₀,hd'])
  have h₂ : F.Chain Λ.T κ.cost α ξ (κ.c*M) u (Λ.μ*s) := fun r hr =>
    hw.chain r ⟨hu.trans hr.1,hr.2.trans hb⟩
  have ht := mul_nonneg κ.rate.le hw.time
  have hp := h₂.paid_full h₁ hu' (by rw [← mul_assoc,Λ.ratio] : Λ.T.margin*(Λ.μ*s) = Shell.δ*s)
    hd' Λ.holder hw.slow ht (hw.inner.trans hu)
    (hw.smooth.trans (pow_le_pow_left₀ hl.le hu 2)) Λ.edge Λ.edge_pos hg hh ho ω
  have hB := (hg.range 0).1.trans (hg.range 0).2
  have hk : ξ ≤ 1/32 := by linarith only [hw.slow,Λ.reserve,Λ.small.2]
  have hn : |H| ≤ J*(Shell.δ*s)^(-(1/32:ℝ)) := by
    rw [abs_of_nonneg hh]
    refine hH'.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hj))
    exact rpow_le_rpow_of_nonpos hd.1 hd'' (by norm_num)
  have hα := (exp_pos _).le.trans hw.signal
  refine hp.mono ((radius_cost Λ hB hH hf hd hj ht ⟨hα,ha⟩ hk hn hω).trans_eq ?_)
  rw [mul_rpow (by unfold Shell.δ; norm_num : 0 ≤ Shell.δ) hs.1.le]
  unfold priceFactor
  ring

theorem transfer_mean (hw : F.PairWindow Λ M α ξ l C p L)
    (ha : α ≤ H₀) (hH : 0 < H₀) (hf : uniformFee Λ H₀)
    (hu : l ≤ u) (hu' : u ≤ Λ.μ)
    (hj : 1 ≤ J) (hh : 0 ≤ H) (hH' : H ≤ J)
    (hg : PositiveSource f B) (hω : |F.correction Λ.μ z ω| ≤ J)
    (ho : ∀ y, dist y (F.position z) ≤ 34*Λ.μ →
      |f y-f (F.position z)| ≤ H*dist y (F.position z)^Λ.σ) :
    |F.one u z f ω| ≤ priceFactor Λ H₀*J := by
  have he := transfer_price hw ha hH hf (right_mem_Ioc.mpr zero_lt_one) hu
    (by rwa [mul_one]) hj hh (by rwa [one_rpow,mul_one]) hg
    (z := z) (ω := ω) (by rwa [mul_one]) (by rwa [mul_one])
  simp only [one_rpow,mul_one] at he
  exact Frame.paid_mean Λ.P.free hw.ready.smooth hg.toCompactSource hg.nonneg he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
