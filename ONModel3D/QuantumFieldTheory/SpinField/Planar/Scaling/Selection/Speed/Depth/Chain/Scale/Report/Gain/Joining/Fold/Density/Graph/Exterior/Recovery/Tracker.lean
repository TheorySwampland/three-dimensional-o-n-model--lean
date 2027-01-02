module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Record
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compare every truncated row with its stationary value. The same observations supply the polynomial identities and the weighted perturbation estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Selection.Path (origin)
open Selection.Path.Series (Family)
open Filter Asymptotics Meet Network Resolve
open Shell (jump)
open scoped Classical Topology

variable (out : Bool)
variable {P X E : Type} [MeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ}
    {γ η ρ σ B C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {K : ℕ → Table.Map (P × ℕ)} {c : ℕ → ℝ} {u : ℤ → E}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 1536

variable [CompleteSpace E] [DiscreteMeasurableSpace P]
    {a : Table.Map (P × ℕ)} {ε : ℝ}

theorem motion_gap (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hw : PositiveScale l w) (hb : Tendsto b l atTop) (hlim : Tendsto K l (𝓝 a))
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hη : η ∈ Set.Ioo γ 1)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hr : γ ≤ ρ*η)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hk : 1/2 < σ*η^k) (h₀ : 1/2 < γ^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (ha : Aligned l w b m ρ σ A T)
    (he : (fun s => origin (A s) - Line.lift P hρ hσ (K s)) =O[l] w) (hε : 0 < ε) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (u : ℤ → E) (U B : ℝ), Rated η u U → Rated γ u B →
      Rated γ (motion out w b m k d L c T 0 s 0 u - total out k d L c a u) (ε*B+C*w s*U) := by
  have hg : γ ∈ Set.Ioc (0:ℝ) 1 := ⟨hγ.1,hγ.2.le⟩
  have hη' := hγ.1.trans hη.1
  have hi : η ∈ Set.Ioc (0:ℝ) 1 := ⟨hη',hη.2.le⟩
  have hj := h₀.trans_le (pow_le_pow_left₀ hγ.1.le hη.1.le k)
  have hq : γ/η ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hγ.1 hη',(div_lt_one hη').mpr hη.1⟩
  obtain ⟨C,hC,h₁⟩ := motion_change out d L hγ.1 hi hρ hr hσ hk hc hw ha he
  let R := factor γ k d L
  let S := factor η k d L
  have hR : 0 ≤ R := factor_nonneg d L hγ.1 h₀
  have hS : 0 ≤ S := factor_nonneg d L hη' hj
  have hp := (hlim.sub_const a).norm.const_mul R
  rw [sub_self,norm_zero,mul_zero] at hp
  have hT := growing hw hb (rate_lt (show 1/2 < 1*γ^k by rwa [one_mul])) 1
  refine ⟨C + R*(‖a‖+1) + S*‖a‖,by positivity,?_⟩
  filter_upwards [hw.pos,h₁,hT,growing hw hb hq 1,hp.eventually_le_const hε,
    hlim.norm.eventually_le_const (lt_add_one ‖a‖)] with s hs h₂ ht ho hp' hn u U B hu hv t
  have hU := rated_nonneg hη' hu
  have hB := rated_nonneg hγ.1 hv
  by_cases h : Inside w b s t
  · let J := depth w (b s) s
    let z := ∑ j ∈ Finset.range J, anchor out k d L c (K s) u t j
    have h₃ : weight γ t * ‖z - total out k d L c (K s) u t‖ ≤ R*(‖a‖+1)*w s*U := by
      rw [norm_sub_rev]
      have hh : rate γ 1 k ^ J ≤ w s := by
        simpa only [pow_one] using ht J (lower_depth w (b s) s)
      exact (total_tail out d L hg h₀ hc (K s) (relax hγ.1 hη.1.le hu) t J).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hn hR) hh
          (pow_pos (rate_lt (show 1/2 < 1*γ^k by rwa [one_mul])).1 J).le
          (by positivity)) hU)
    have h₄ : weight γ t * ‖total out k d L c (K s) u t - total out k d L c a u t‖ ≤ ε*B := by
      rw [← total_sub out d L hg h₀ hc _ _ hv]
      exact (total_bound out d L hg h₀ hc _ hv t).trans (mul_le_mul_of_nonneg_right hp' hB)
    have h₅ : weight γ t * ‖motion out w b m k d L c T 0 s 0 u t - z‖ ≤ C*w s*U :=
      h₂ u U hu t h
    rw [Pi.sub_apply]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ z _)
      (weight_pos hγ.1 t).le).trans ?_
    rw [mul_add]
    refine (add_le_add h₅ (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (total out k d L c (K s) u t) _)
      (weight_pos hγ.1 t).le)).trans ?_
    rw [mul_add]
    linarith only [h₃,h₄,show 0 ≤ S*‖a‖*w s*U by positivity]
  have ht' : weight (γ/η) t ≤ w s := by
    have hr' := lt_of_not_ge (show ¬ |(t:ℝ)| ≤ (b s:ℝ)*window w s from h)
    simpa only [weight,pow_one] using ho t.natAbs (by simpa using hr'.le)
  rw [Pi.sub_apply,motion_out out _ _ _ _ _ h,zero_sub,norm_neg]
  have hh : weight γ t = weight (γ/η) t * weight η t := by
    rw [weight_ratio,mul_assoc,inv_mul_cancel₀ (weight_pos hη' t).ne',mul_one]
  rw [hh,mul_assoc]
  refine (mul_le_mul ht' (total_bound out d L hi hj hc a hu t)
    (mul_nonneg (weight_pos hη' t).le (norm_nonneg _)) hs.le).trans ?_
  change w s * (S * ‖a‖ * U) ≤ _
  have h₆ : 0 ≤ (C+R*(‖a‖+1))*w s*U := by positivity
  have h₇ : 0 ≤ ε*B := by positivity
  linarith only [h₆,h₇]

end

section

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Meet.Weight (Coeff)
open scoped Classical Topology

variable (out : Bool)
variable {P X D E : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {K : ℕ → Table.Map (P × ℕ)}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 1536

variable {a : Table.Map (P × ℕ)} {c : ℕ → ℝ} {r : Weights k γ η}

abbrev Ledger (l : Filter ℕ) (w : ℕ → ℝ) (T : Line.Trace X P)
    (K : ℕ → Table.Map (P × ℕ)) (r : Weights k γ η) :=
  ∀ i, Record l w T K k (r.rate i) (r.rate (i+1))

def Tracked (R : Ledger l w T K r) (b m : ℕ → ℕ) : Prop :=
  ∀ i, (R i).Exact b m

namespace Tracked

variable {R : Ledger l w T K r} (h : Tracked R b m)
    (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)

include h

theorem pays (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (n : ℕ) :
    Pays l r.rate (motion out w b m k d L c T n) := by
  intro i
  have hi := r.interval (i+1)
  exact motion_price out d L (r.interval i).1 ⟨hi.1,hi.2.le⟩ (R i).time.1
    (R i).extra.le (R i).shell.1 (R i).charge hc (h i) (R i).bounded n

theorem graded (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (c : ℕ → ℝ) (n : ℕ) :
    Graded l D n (motion out w b m k d L c T n) :=
  motion_graded out k d L c T D (h 0) (R 0).time.1 (R 0).shell.1 n

theorem zero (c : ℕ → ℝ) :
    ∀ᶠ s in l, ∀ x, motion out w b m k d L c T 0 s x = motion out w b m k d L c T 0 s 0 :=
  motion_zero out k d L c T (h 0) (R 0).time.1 (R 0).shell.1

theorem perturbs [CompleteSpace E]
    (hw : PositiveScale l w) (hb : Tendsto b l atTop) (hlim : Tendsto K l (𝓝 a))
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) :
    Perturbs l w r.rate (fun s => motion out w b m k d L c T 0 s 0)
      (total out k d L c a) := by
  intro i ε hε
  exact motion_gap out d L hw hb hlim (r.interval i) ⟨r.grows i,(r.interval (i+1)).2⟩
    (R i).time (R i).extra.le (R i).shell (R i).charge (r.pays i)
    hc (h i) (R i).small hε

end Tracked

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
