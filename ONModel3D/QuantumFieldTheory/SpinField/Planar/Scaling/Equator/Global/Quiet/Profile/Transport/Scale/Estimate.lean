module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plain.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both finite Ward bounds at their actual output apertures. No smoothness
or support constants of the optical length enter the bounds except through
the stated physical test class. -/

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

variable {K₀ : ℝ}

def markedCost (E : Engine F B) (Λ : Shell F.ν B κ)
    (α J H₀ q v r K J₀ L₀ K₀ : ℝ) :=
  E.modelCost κ q v J₀ L₀ K₀ (J*B) (priceFactor Λ H₀*J) +
    2*remainderCost E Λ α J H₀ q v r K

theorem Scope.marked (h : Scope E Λ M α J H₀ q v r p K)
    (ha : E.ScalarInput κ q J₀ L₀ K₀) (hf : Regular B E.D M f ω) (i : Fin 3) :
    |Ward.marked F q i f ω-2*F.moment q E.u r E.R f ω i| ≤
      markedCost E Λ α J H₀ q v r K J₀ L₀ K₀ := by
  have he := h.valid.model ha hf h.central h.special h.small (h.weight hf)
    (h.rule.mean hf ⟨h.scale.2.1,h.outer⟩ 0) i
  refine (abs_sub_le _ _ _).trans (add_le_add he ?_)
  rw [h.valid.split hf.source h.radii.1 h.size.2.2.1 h.separate h.order.1 h.order.2.1 ω i,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (h.remainder hf i) zero_le_two

theorem Scope.plain (h : Scope E Λ M α J H₀ q v r p K)
    (hw : F.PairWindow Λ M α ξ E.u C p L)
    (hR : E.D+1 ≤ E.R) (hf : Regular B E.D M f ω) (ho : ‖o‖ ≤ E.D) :
    |scalar F (dilation o) f ω - total F q E.R f ω| ≤ E.denominatorCost +
      switchCost Λ.P Λ.T κ.cost α Λ.K (κ.c*M) ξ Λ.σ E.D q := by
  have hc : Corridor F Λ.P Λ.T κ.cost α Λ.K (κ.c*M) ξ Λ.σ E.u :=
    ⟨hw.ready,hw.chain,Λ.holder,(shell_exp Λ).1.2,hw.slow,mul_nonneg κ.rate.le hw.time,
      hw.inner,hw.smooth,Λ.edge,Λ.edge_pos⟩
  have ht : Λ.T.margin*q ≤ 1/8 := by
    refine (mul_le_mul_of_nonneg_left h.outer (by linarith only [Λ.T.margin_ge])).trans ?_
    rw [Λ.ratio]
    unfold Shell.δ
    norm_num
  exact plain_estimate h.valid.system h.valid.outer hc h.scale.2.1 ht
    (by linarith only [fraction_small Λ,h.outer]) hR hf ho

theorem Scope.estimate (h : Scope E Λ M α J H₀ q v r p K)
    (ha : E.ScalarInput κ q J₀ L₀ K₀) (hw : F.PairWindow Λ M α ξ E.u C p L)
    (hR : E.D+1 ≤ E.R) (w : Rigid.Special.Source.Lattice.Window) (hq : w.u = q)
    (hu : w.v = E.u) (hr : w.a = r) (hL : w.L = E.R)
    (h₁ : E.denominatorCost + switchCost Λ.P Λ.T κ.cost α Λ.K (κ.c*M) ξ Λ.σ E.D q ≤ e)
    (h₂ : markedCost E Λ α J H₀ q v r K J₀ L₀ K₀ ≤ e) :
    Estimate F w B E.D M e := by
  constructor
  · intro f ω hf o ho
    rw [hq,hL]
    exact (h.plain hw hR hf ho).trans h₁
  intro f ω hf i
  rw [hq,hu,hr,hL]
  exact (h.marked ha hf i).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
