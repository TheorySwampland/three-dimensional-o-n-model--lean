module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Rule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a shell outside the tiny magnetic hole use the original source
modulus. If the shell meets the hole, the increase in the Hölder constant
is at most the inverse shell radius to the small Hölder exponent. -/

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

theorem test_width (Λ : Shell ν B κ) (hs : s ∈ Ioc (0:ℝ) 1) :
    34*(Λ.μ*s) ≤ 1 ∧ 34*(Λ.μ*s) ≤ s/2 := by
  have he := mul_le_mul_of_nonneg_right Λ.fraction.2 hs.1.le
  unfold Shell.δ at he
  constructor <;> linarith only [he,hs.1,hs.2]

theorem local_modulus (h : Rule E Λ M α J H₀) (hf : Regular B E.D M f ω)
    (hv : 0 < v) (hs : s ∈ Ioc (0:ℝ) 1) (hz : s ≤ ‖F.position z‖)
    (hy : dist y (F.position z) ≤ 34*(Λ.μ*s)) :
    |F.blank v 0 f y - F.blank v 0 f (F.position z)| ≤
      J*s^(-(1/32:ℝ)) * dist y (F.position z)^Λ.σ := by
  obtain ⟨hl,hr⟩ := test_width Λ hs
  have hd := zero_le_one.trans h.valid.outer.unit
  have hh := one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2
    (by norm_num : -(1/32:ℝ) ≤ 0)
  have hk := Λ.edge_pos
  have hb := h.source
  have hp := hs.1
  rcases le_or_gt s (8*v) with he|he
  · have hm : v^(-Λ.σ) ≤ 8*s^(-(1/32:ℝ)) := by
      have hn := (shell_exp Λ).1
      calc
        _ ≤ (s/8)^(-Λ.σ) :=
          rpow_le_rpow_of_nonpos (by positivity) (by linarith only [he]) (neg_nonpos.mpr hn.1.le)
        _ = (8:ℝ)^Λ.σ*s^(-Λ.σ) := by
          rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ) ≤ 8),
            div_inv_eq_mul,mul_comm]
        _ ≤ _ := mul_le_mul
          ((rpow_le_rpow_of_exponent_le (by norm_num) hn.2).trans_eq (rpow_one _))
          (rpow_le_rpow_of_exponent_ge hp hs.2 (neg_le_neg (shell_exp Λ).2)) (by positivity)
          (by norm_num)
    refine (hf.blank_holder F Λ.edge hk hv hd (shell_exp Λ).1 _ _ (hy.trans hl)).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hc := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ B*(1+Λ.K))
    exact (add_le_add (le_mul_of_one_le_right hd hh) hc).trans ((le_of_eq (by ring :
      E.D*s^(-(1/32:ℝ)) + B*(1+Λ.K)*(8*s^(-(1/32:ℝ))) =
        (E.D+8*B*(1+Λ.K))*s^(-(1/32:ℝ)))).trans
        (mul_le_mul_of_nonneg_right h.budget (by positivity)))
  have hn := norm_le_norm_add_norm_sub y (F.position z)
  rw [← dist_eq_norm] at hn
  have h₁ : 4*v ≤ ‖y‖ := by linarith only [hn,hy,hr,he,hz]
  have h₂ : 4*v ≤ ‖F.position z‖ := by linarith only [hv,he,hz]
  rw [blank_factor,blank_factor,cut_zero hv h₁,cut_zero hv h₂,sub_zero,mul_one,mul_one]
  exact (hf.holder hd (shell_exp Λ).1.2 (hy.trans hl)).trans
    (mul_le_mul_of_nonneg_right (h.limit.trans (le_mul_of_one_le_right
      (zero_le_one.trans h.large) hh)) (by positivity))

theorem Rule.transfer (h : Rule E Λ M α J H₀) (hs : s ∈ Ioc (0:ℝ) 1) (hu : E.u ≤ Λ.μ*s)
    (hf : PositiveSource f B) (ω : Point 2 → ℝ)
    (ho : ∀ y, dist y (F.position z) ≤ 34*(Λ.μ*s) →
      |f y-f (F.position z)| ≤ J*s^(-(1/32:ℝ))*dist y (F.position z)^Λ.σ) :
    Paid (F.region z (Shell.δ*s)) (F.site f) (F.insert E.u z f ω)
      (priceFactor Λ H₀*J*s^(-(49/16:ℝ))) := by
  obtain ⟨_,_,_,_,hw⟩ := h.sample
  have hj := h.large
  have hs' := hs.1
  have hm := (fraction_le Λ).trans (by unfold Shell.δ; norm_num : Shell.δ ≤ 1)
  have hh := (mul_le_of_le_one_right Λ.fraction.1.le hs.2).trans hm
  exact transfer_price hw h.size h.constant h.fee hs le_rfl hu hj (by positivity) le_rfl hf
    (h.bound ⟨hu,hh⟩ z ω) ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
