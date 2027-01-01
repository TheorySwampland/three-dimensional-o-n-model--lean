module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Scope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the four pieces of the discrepancy. Only the signed scalar pair
uses the polar first-moment gain. The three remaining prices are absolute. -/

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

def scalarRingFee (Λ : Shell ν B κ) (α J H₀ q r K : ℝ) :=
  K*(J*q^(-Λ.σ))^2*α^2*(4*r)^Λ.η +
    priceFactor Λ H₀*(J*q^(-Λ.σ))*ballFee r (priceFactor Λ H₀*(J*q^(-Λ.σ)))

def remainderCost (E : Engine F B) (Λ : Shell F.ν B κ) (α J H₀ q v r K : ℝ) :=
  scalarRingFee Λ α J H₀ q r K + J*B*radialFee r (jointFee Λ J H₀) +
    priceFactor Λ H₀*J*ballFee r (priceFactor Λ H₀*J) +
    J*B*farFee E.R (remoteFee E Λ J H₀ v q)

namespace Scope

variable (h : Scope E Λ M α J H₀ q v r p K)
include h

theorem connected (hf : Regular B E.D M f ω) (i : Fin 3) :
    |quadrature F E.R i (bandGate F r E.b) (productRead F E.u E.u (F.blank q 0 f) ω)| ≤
      K*(J*q^(-Λ.σ))^2*α^2*(4*r)^Λ.η := by
  have hb := h.valid.center.1
  have hr := h.radii.2.2
  have hd : E.b ≤ 4*r := by linarith only [hb,h.order.1]
  have hR : r ≤ E.R := by linarith only [hr,h.order.2.1]
  obtain ⟨ha,hc,hj⟩ := h.budget
  have he := h.access _ hj _ _ ha hc _ _ (h.pair_source hf) _ le_rfl E.b h.inner
    ((mul_le_mul_of_nonneg_left hd (by linarith only [Λ.wide.2])).trans h.margin)
  exact he.2 _ hd h.margin _ _ (F.radial_cut hb hr hR) i

theorem scalar_ring (hf : Regular B E.D M f ω) (i : Fin 3) :
    |quadrature F E.R i (bandGate F r E.b) (partialRead F q E.u f ω F.A)| ≤
      scalarRingFee Λ α J H₀ q r K := by
  have hu := h.scale.2.1.trans h.outer
  have hp := h.rule.positive
  have hj := h.budget.2.2
  have hh := h.rule.blank_mean hf h.radii.2.1 hu
  exact scalar_sum_bound E.g.price.free h.valid.fine.smooth hf.source h.valid.active.1 h.scale.1
    (h.connected hf i) (hh 0)
    (band_sum h.radii.2.2 h.order.2.1 h.order.2.2 (by positivity)
      (fun z _ => hh z) i E.b)

theorem point_ring (hf : Regular B E.D M f ω) (i : Fin 3) :
    |quadrature F E.R i (bandGate F r E.b) (partialRead F v E.u f ω (F.point 0))| ≤
      radialFee r (jointFee Λ J H₀) := by
  have hb := h.valid.center.1
  have hr := h.radii.2.2
  have hd : E.b ≤ 4*r := by linarith only [hb,h.order.1]
  have hR : r ≤ E.R := by linarith only [hr,h.order.2.1]
  exact radial_sum hb hr hd hR h.mesh h.rule.joint_nonneg
    (fun s hs z hz => h.rule.near hf h.radii.1 ⟨hb.trans_le hs.1,hs.2.trans h.room⟩
      (h.inner.trans (mul_le_mul_of_nonneg_left hs.1 Λ.fraction.1.le)) hz.1) i

theorem far (hf : Regular B E.D M f ω) (i : Fin 3) :
    |quadrature F E.R i (bandGate F E.R r) (pointError F v E.u f ω)| ≤
      farFee E.R (remoteFee E Λ J H₀ v q) := by
  have hd : E.d ≤ v := by linarith only [h.valid.inside,h.special,h.valid.active.2.1]
  have hh := h.rule.remote_nonneg h.radii.1 h.radii.2.1.1
  have hR := h.valid.center.1.trans_le h.valid.center.2
  exact far_sum h.radii.2.2 hR (by linarith only [h.valid.outer.spacing.fine]) hh
    (fun _ hz => h.rule.remote hf hd h.split h.radii.2.1 h.scale.2.2
      (h.size.2.2.2.1.trans hz.le)) i

theorem remainder (hf : Regular B E.D M f ω) (i : Fin 3) :
    |nearRemainder E q v r f ω i| ≤ remainderCost E Λ α J H₀ q v r K := by
  have ha := h.scalar_ring hf i
  have hm := h.point_ring hf i
  have hv := h.far hf i
  have hj := h.rule.large
  have h₀ := h.rule.positive
  have hd := h.rule.mean hf ⟨h.scale.2.1,h.outer⟩ 0
  have hs := outer_sum (V₁ := oneRead F E.u f ω) h.radii.2.2 h.order.2.1 h.order.2.2
    (by positivity : 0 ≤ priceFactor Λ H₀*J)
    (fun z _ => h.rule.mean hf ⟨le_rfl,h.scale.2.1.trans h.outer⟩ z) i
  have hw := h.weight hf
  have hB := h.rule.source
  rw [nearRemainder,remainderCost]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add ha ?_)) ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul hw hm (abs_nonneg _) (by positivity)
  · rw [abs_mul]; exact mul_le_mul hd hs (abs_nonneg _) (by positivity)
  rw [abs_mul]
  exact mul_le_mul hw hv (abs_nonneg _) (by positivity)

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
