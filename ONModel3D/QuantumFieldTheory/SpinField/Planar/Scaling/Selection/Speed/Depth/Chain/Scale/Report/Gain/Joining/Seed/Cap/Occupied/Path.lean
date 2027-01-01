module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Decode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum the two remaining compatible families at the terminal scale.
Their factors are tested jointly, without assuming independence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {g : Layer V} {h : Layer W}
  {R C L u H B : ℝ} {K j n : ℕ} {x : V}
  {c : Layer.Combine g h R C L}

variable {q A : ℝ} {P U : Portion g} {φ : Pair g}

def Limit (g : Layer V) (x : V) (P U : Portion g) (φ : Pair g) (H A q : ℝ) :=
  ∃ w : Finset g.X → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i ∈ g.S, w i) ≤ A ∧
    ∀ s ∈ g.G.families P.domain, ∀ t ∈ g.G.families U.domain,
      ‖φ (∏ i ∈ s, g.graph x i) (∏ i ∈ t, g.graph x i)‖ ≤
        H*q * (∏ i ∈ s, w i) * ∏ i ∈ t, w i

theorem sum_bound {w : Finset g.X → ℝ} (hw : ∀ i, 0 ≤ w i)
    (ha : (∑ i ∈ g.S, w i) ≤ A) (P : Portion g) :
    (∑ s ∈ g.G.families P.domain, ∏ i ∈ s, w i) ≤ exp A := by
  apply le_trans _ (Real.exp_le_exp.mpr ha)
  have hh : g.G.families P.domain ⊆ g.S.powerset :=
    (filter_subset _ _).trans (powerset_mono.mpr P.inside)
  refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => prod_nonneg fun _ _ => hw _)).trans ?_
  rw [← prod_one_add,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (hw i))
    (fun i _ => (add_comm _ _).trans_le (Real.add_one_le_exp _))

theorem Limit.close (h : Limit g x P U φ H A q) (hH : 0 ≤ H) (hq : 0 ≤ q) :
    ‖φ (partition g x P) (partition g x U)‖ ≤ H*q*exp A*exp A := by
  obtain ⟨w,hw,ha,he⟩ := h
  have hn := Real.exp_pos A
  unfold partition Gas.partition
  rw [map_sum φ,LinearMap.sum_apply]
  simp_rw [map_sum]
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ s ∈ g.G.families P.domain, H*q*(∏ i ∈ s, w i)*exp A := by
      refine sum_le_sum fun s hs => ?_
      refine (norm_sum_le ..).trans ?_
      refine (sum_le_sum (he s hs)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_bound hw ha U)
        (mul_nonneg (mul_nonneg hH hq) (prod_nonneg fun _ _ => hw _))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_bound hw ha P) (mul_nonneg hH hq)) hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! The ordinary terminal disk gives a lower bound for the final
factor in the squared normalization. This estimate uses the real
value on the same orbit. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N K j n : ℕ} {R C L u H A q : ℝ} {b : Domain V N R C L} {x : ∀ i, V i}

def terminal (H A : ℝ) := 4*H*exp A*exp A

theorem half (b : Domain V N R C L) {y : V N} (hy : ‖y‖ ≤ R+R) :
    1/2 ≤ (b.layer N).Z y := by
  have h := b.terminal
  have hu : ‖y‖ ≤ 5*R := by linarith only [h.radius,hy]
  have he := h.near _ ((Cauchy.apply_le b.ι h.contract y).trans hu)
  rw [h.real _ hu,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (abs_nonneg ((b.layer N).Z y-1))
  linarith only [he,ht,neg_le_abs ((b.layer N).Z y-1)]

theorem last (hH : 0 ≤ H) (hq : 0 ≤ q) (hx : ‖x N‖ ≤ R+R)
    {P U : Portion (b.layer N)} {φ : Pair (b.layer N)}
    (h : Limit (b.layer N) (x N) P U φ H A q) :
    Retained (Cap.scalar b.tower x) K N u (terminal H A) N n q
      (φ (partition (b.layer N) (x N) P) (partition (b.layer N) (x N) U)) := by
  have hh : 1/2 ≤ Cap.scalar b.tower x N := by
    rw [Cap.scalar,← b.tower.last _ hx]
    change 1/2 ≤ b.Z N (x N)
    rw [Domain.Z,Nat.sub_self,Domain.read]
    exact half b hx
  refine .last ((h.close hH hq).trans ?_)
  have he := pow_le_pow_left₀ (by norm_num) hh 2
  have ht : 0 ≤ terminal H A*q := by unfold terminal; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left he ht)
  unfold terminal
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end

/-! Keep track of the two sets of occupied sites and the joint
exterior readout on the actual pressure stack. The sets need not
coincide, even when their initial holes do. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open Spherical.Pressure
open Real (exp)
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N K j n : ℕ} {R C L u H A q : ℝ} {b : Domain V N R C L} {x : ∀ i, V i}


structure Path (b : Domain V N R C L) (x : ∀ i, V i) (K : ℕ) (u H A : ℝ) where
  step : ∀ j, ∀ hj : j < N, Step (b.step j hj) (x j) K j u
  fitting : ∀ j, Portion (b.layer j) → Portion (b.layer j) → Pair (b.layer j) → ℝ → Prop
  left : ∀ {j} (hj : j < N) {P U φ q}, fitting j P U φ q →
    ∀ s ∈ (b.layer j).G.families U.domain,
      (step j hj).Swap P φ (∏ i ∈ s, (b.layer j).graph (x j) i)
  right : ∀ {j} (hj : j < N) {P U φ q}, fitting j P U φ q →
    ∀ e : (step j hj).stage.Choice P.roots,
    ∀ t ∈ (b.layer (j+1)).G.families (away (b.layer (j+1)).H (b.layer (j+1)).S e.occupied),
      (step j hj).Swap U φ.flip ((step j hj).fixed P e *
        ∏ i ∈ t, (b.step j hj).r.result (output (b.step j hj) (x j)) i)
  parent : ∀ {j} (hj : j < N) {P U φ q}, fitting j P U φ q →
    ∀ e : (step j hj).stage.Choice P.roots,
    ∀ f : (step j hj).stage.Choice U.roots,
      ∃ ψ, (step j hj).Decode P U φ e f (x (j+1)) ψ ∧
        fitting (j+1) (Portion.all _ e.occupied) (Portion.all _ f.occupied) ψ (q*e.factor*f.factor)
  endBound : ∀ {P U φ q}, fitting N P U φ q → Limit (b.layer N) (x N) P U φ H A q

theorem pressure_eq (s : Path b x K u H A) (hj : j < N) :
    (b.layer j).G.partition (input (b.step j hj) (x j)) (b.layer j).S =
      (Cap.scalar b.tower x j : ℂ) := by
  change _ = ((exp ((b.layer j).count * b.P j (x j)) : ℝ) : ℂ)
  rw [Domain.P,dite_eq_left hj]
  exact (s.step j hj).pay

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
