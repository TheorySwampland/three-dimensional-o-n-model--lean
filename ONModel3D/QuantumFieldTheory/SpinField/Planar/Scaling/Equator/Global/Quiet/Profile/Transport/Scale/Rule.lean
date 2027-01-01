module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the source bound on the observation ball, independently of the magnetic
and tensor holes. The optical parameter is used at the same scale on both sides. -/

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

structure Rule (E : Engine F B) (Λ : Shell F.ν B κ) (M α J H₀ : ℝ) : Prop where
  valid : E.Valid
  sample : ∃ ξ C p L, F.PairWindow Λ M α ξ E.u C p L
  size : α ≤ H₀
  constant : 0 < H₀
  fee : uniformFee Λ H₀
  source : 0 ≤ B
  budget : E.D + 8*B*(1+Λ.K) ≤ J
  count : ∀ y ∈ Icc E.u 1, |F.count y| + (3+E.H) ≤ J

theorem shell_exp (Λ : Shell ν B κ) : Λ.σ ∈ Ioc (0:ℝ) 1 ∧ Λ.σ ≤ 1/32 :=
  ⟨⟨Λ.holder.1,by linarith only [Λ.reserve,Λ.small.2]⟩,
    by linarith only [Λ.reserve,Λ.small.2]⟩

namespace Rule

variable (h : Rule E Λ M α J H₀)
include h

theorem limit : E.D ≤ J := (le_add_of_nonneg_right
  (mul_nonneg (mul_nonneg (by norm_num) h.source) (add_nonneg zero_le_one Λ.edge_pos.le))).trans h.budget

theorem large : 1 ≤ J := h.valid.outer.unit.trans h.limit

theorem positive : 0 < priceFactor Λ H₀ := factor_pos Λ h.source h.constant

theorem bound {y : ℝ} (hy : y ∈ Icc E.u 1) (z : Site) (ω : Point 2 → ℝ) :
    |F.correction y z ω| ≤ J := by
  have hc := counter_le h.valid.system.slope (le_refl |F.count y|) ω (F.position z)
  exact hc.trans (h.count y hy)

theorem mean (hf : Regular B E.D M f ω) (hu : u ∈ Icc E.u Λ.μ) (z : Site) :
    |F.one u z f ω| ≤ priceFactor Λ H₀*J := by
  obtain ⟨_,_,_,_,hw⟩ := h.sample
  have hm := fraction_small Λ
  have ht := (h.valid.outer.unit)
  exact transfer_mean hw h.size h.constant h.fee hu.1 hu.2 h.large (zero_le_one.trans ht) h.limit
    hf.source (h.bound ⟨hu.1.trans hu.2,by linarith only [hm]⟩ z ω)
    (fun _ hy => hf.holder (zero_le_one.trans ht) (shell_exp Λ).1.2 (hy.trans hm))

theorem blank_mean (hf : Regular B E.D M f ω) (hq : q ∈ Ioc (0:ℝ) 1)
    (hu : E.u ≤ Λ.μ) (z : Site) :
    |F.one E.u z (F.blank q 0 f) ω| ≤ priceFactor Λ H₀*(J*q^(-Λ.σ)) := by
  obtain ⟨_,_,_,_,hw⟩ := h.sample
  have hm := fraction_small Λ
  have hd := zero_le_one.trans h.valid.outer.unit
  have hp := Λ.edge_pos
  have hb := h.source
  have he := one_le_rpow_of_pos_of_le_one_of_nonpos hq.1 hq.2 (neg_nonpos.mpr Λ.holder.1.le)
  have hx := le_mul_of_one_le_right (zero_le_one.trans h.large) he
  have hh : E.D+B*(1+Λ.K)*q^(-Λ.σ) ≤ J*q^(-Λ.σ) := by
    have ht : E.D+B*(1+Λ.K) ≤ J := by
      linarith only [h.budget,mul_nonneg hb (by positivity : 0 ≤ 1+Λ.K)]
    exact (add_le_add (le_mul_of_one_le_right hd he) le_rfl).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right ht (by positivity))
  exact transfer_mean hw h.size h.constant h.fee le_rfl hu (h.large.trans hx)
    (by positivity) hh (hf.source.blank F q 0)
    ((h.bound ⟨hu,by linarith only [hm]⟩ z ω).trans hx)
    (fun _ hy => hf.blank_holder F Λ.edge hp hq.1 hd (shell_exp Λ).1 _ _ (hy.trans hm))

theorem fixed_pair (hf : PositiveSource f B) (hs : s ∈ Ioc (0:ℝ) 1)
    (hw : E.u ≤ Λ.μ*s) (hz : s ≤ ‖F.position z‖) :
    F.Pairing f z (Shell.δ*s) (Shell.δ*s) Λ.D := by
  obtain ⟨_,_,_,_,h₀⟩ := h.sample
  have hv : E.u ≤ s := hw.trans
    ((mul_le_mul_of_nonneg_right Λ.fraction.2 hs.1.le).trans (local_radius hs).2.2)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by unfold Shell.δ; norm_num : 0 ≤ Shell.δ)) (exp_pos F.t).le
  have hd := hw.trans (mul_le_mul_of_nonneg_right Λ.fraction.2 hs.1.le)
  have hr := h₀.ready.radius.trans (h₀.ready.room.trans hd)
  exact Frame.pairing Λ.P.free h₀.ready.smooth hf.toCompactSource hf.nonneg Λ.separate
    (h₀.large.trans hm) (h₀.ready.large.trans (mul_le_mul_of_nonneg_right hr (exp_pos _).le))
    (by unfold Shell.δ; linarith only [hz])

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
