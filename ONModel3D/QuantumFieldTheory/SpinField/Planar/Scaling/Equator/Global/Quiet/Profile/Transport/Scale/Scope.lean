module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Scale.Pair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometry of the two center holes. The smaller one may be chosen after the
outer spatial cutoff, without changing the aperture in the target moment. -/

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

structure Scope (E : Engine F B) (Λ : Shell F.ν B κ) (M α J H₀ q v r p K : ℝ) : Prop where
  rule : Rule E Λ M α J H₀
  access : F.NearExchange Λ M α E.u K p
  optical : 0 ≤ p
  envelope : exp (p*M) ≤ J
  separate : 4*q+4*E.u ≤ r
  room : 4*r ≤ 1
  margin : Λ.W*(4*r) ≤ 1/8
  outer : q ≤ Λ.μ
  inner : E.u ≤ Λ.μ*E.b
  central : 4*E.b+34*E.u ≤ v
  special : 4096*E.b ≤ v
  split : v ≤ Shell.δ*q
  small : 10^8*v ≤ 1

namespace Scope

variable (h : Scope E Λ M α J H₀ q v r p K)
include h

theorem valid : E.Valid := h.rule.valid

theorem size : 0 < E.b ∧ E.b ≤ v ∧ v ≤ q ∧ q ≤ r ∧ r ≤ 1 := by
  have he := h.valid.center.1
  have hu := h.valid.active.1
  have hv := h.split
  unfold Shell.δ at hv
  refine ⟨he,?_,?_,?_,?_⟩ <;> linarith only [he,hu,hv,h.special,h.separate,h.room]

theorem radii : 0 < v ∧ q ∈ Ioc (0:ℝ) 1 ∧ 0 < r := by
  obtain ⟨hb,he,hv,hq,hr⟩ := h.size
  exact ⟨hb.trans_le he,⟨(hb.trans_le he).trans_le hv,hq.trans hr⟩,
    (((hb.trans_le he).trans_le hv).trans_le hq)⟩

theorem mesh : 128 ≤ E.b*exp F.t := by
  have hl := h.valid.system.mesh.fine
  have hb := h.valid.center.1
  have hm := fraction_small Λ
  have hu := h.inner.trans (mul_le_of_le_one_left hb.le (by linarith only [hm]))
  exact hl.trans (mul_le_mul_of_nonneg_right hu (exp_pos F.t).le)

theorem scale : 4*E.u ≤ q ∧ E.u ≤ q ∧ E.u ≤ Λ.μ*q := by
  obtain ⟨hb,_,hv,_,_⟩ := h.size
  have hu := h.valid.active.1
  exact ⟨by linarith only [h.central,hv,hu,hb],by linarith only [h.central,hv,hu,hb],
    h.inner.trans (mul_le_mul_of_nonneg_left (by linarith only [h.central,hv,hu,hb])
      Λ.fraction.1.le)⟩

theorem order : 4*E.b ≤ r ∧ 4*r ≤ E.R ∧ 1 ≤ 4*r*exp F.t := by
  obtain ⟨hb,_,hv,hq,_⟩ := h.size
  have hu := h.valid.active.1
  have ht : 4*E.b ≤ r := by linarith only [h.central,hv,hu,hq]
  exact ⟨ht,h.room.trans (h.valid.outer.unit.trans h.valid.outer.wide),by
    linarith only [h.mesh,mul_le_mul_of_nonneg_right (by linarith only [hb,ht] :
      E.b ≤ 4*r) (exp_pos F.t).le]⟩

theorem weight (hf : Regular B E.D M f ω) : |magneticWeight F q f ω| ≤ J*B := by
  rw [magneticWeight,abs_mul,abs_of_nonneg (hf.range 0).1]
  exact mul_le_mul (h.rule.bound ⟨h.scale.2.1,h.radii.2.1.2⟩ 0 ω)
    (hf.range 0).2 (hf.range 0).1 (zero_le_one.trans h.rule.large)

theorem pair_source (hf : Regular B E.D M f ω) :
    F.PairSource Λ M p (E.D+B*(1+Λ.K)*q^(-Λ.σ)) (exp (p*M)) (F.blank q 0 f) ω := by
  have hB := h.rule.source
  have hK := Λ.edge_pos
  have hp := h.radii.2.1.1
  have hd := h.valid.outer.unit
  refine ⟨hf.source.blank F q 0,by positivity,fun z _ y hy =>
    hf.blank_holder F Λ.edge hK hp (zero_le_one.trans hd) (shell_exp Λ).1 _ _
      (hy.trans (fraction_small Λ)),fun z hz => ?_⟩
  have he := hf.length _ (hz.trans (by linarith only [hd]))
  exact ⟨he,exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left he h.optical])⟩

theorem budget :
    |E.D+B*(1+Λ.K)*q^(-Λ.σ)| ≤ J*q^(-Λ.σ) ∧ |exp (p*M)| ≤ J*q^(-Λ.σ) ∧
      1 ≤ J*q^(-Λ.σ) := by
  have hB := h.rule.source
  have hK := Λ.edge_pos
  have hp := h.radii.2.1
  have hd := h.valid.outer.unit
  have he := one_le_rpow_of_pos_of_le_one_of_nonpos hp.1 hp.2 (neg_nonpos.mpr Λ.holder.1.le)
  have hx := le_mul_of_one_le_right (zero_le_one.trans h.rule.large) he
  rw [abs_of_nonneg (by positivity : 0 ≤ E.D+B*(1+Λ.K)*q^(-Λ.σ)),abs_of_pos (exp_pos _)]
  refine ⟨?_,h.envelope.trans hx,h.rule.large.trans hx⟩
  have hh : E.D+B*(1+Λ.K) ≤ J := by
    linarith only [h.rule.budget,mul_nonneg hB (by positivity : 0 ≤ 1+Λ.K)]
  exact (add_le_add (le_mul_of_one_le_right (zero_le_one.trans hd) he) le_rfl).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hh (by positivity))

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
