module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price the terms of the truncated operator using their actual shifts, and sum the frozen row with a geometric tail on every admissible bounded orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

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

open Shell (jump)
variable (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) {c : ℕ → ℝ}

theorem motion_price (hγ : 0 < γ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hρ : 0 < ρ) (hr : γ ≤ ρ*η) (hσ : 0 < σ) (hk : 1/2 < σ*η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (ha : Aligned l w b m ρ σ A T) (hb : BoundedCoeff l A) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ (u : ℤ → E) (B : ℝ),
      Rated η u B → Rated γ (motion out w b m k d L c T n s x u) (C*B) := by
  have h := (rate_lt hk).2
  have h₁ := hη.1
  have hz := sub_pos.mpr h
  obtain ⟨C,hC,ht⟩ := ha.bounded hb hρ hσ n
  refine ⟨costRow η k d L * (1-rate η σ k)⁻¹ * C,by unfold costRow; positivity,?_⟩
  filter_upwards [ht] with s hs x hx u B hu t
  by_cases hi : Inside w b s t
  · rw [motion_in out _ _ _ _ _ hi]
    exact partial_cost out hγ hη hρ hr hσ hk d L hc t (depth w (b s) s)
      (a := fun j => traceAt T s (m s) x t j n) hC (fun j hj => hs x hx t j hi hj) hu
  have hB := (mul_nonneg (weight_pos hη.1 t).le (norm_nonneg _)).trans (hu t)
  rw [motion_out out _ _ _ _ _ hi,norm_zero,mul_zero]
  unfold costRow
  positivity

def anchor (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (a : Table.Map (P × ℕ)) (u : ℤ → E) (t : ℤ) (j : ℕ) :=
  (c j • L (Boundary.level _ j a)) (u (t+jump k out d j))

theorem motion_change (hγ : 0 < γ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hr : γ ≤ ρ*η)
    (hσ : σ ∈ Set.Ioo (0:ℝ) 1) (hk : 1/2 < σ*η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j)
    (hw : PositiveScale l w) (ha : Aligned l w b m ρ σ A T)
    (he : (fun s => origin (A s) - Line.lift P hρ hσ (K s)) =O[l] w) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (u : ℤ → E) (B : ℝ), Rated η u B →
      ∀ t, Inside w b s t →
        weight γ t * ‖motion out w b m k d L c T 0 s 0 u t -
          ∑ j ∈ Finset.range (depth w (b s) s), anchor out k d L c (K s) u t j‖ ≤ C*w s*B := by
  obtain ⟨C,hC,h⟩ := ha.moving hρ hσ hw he
  have h₁ := hη.1
  have h₂ := sub_pos.mpr (rate_lt hk).2
  refine ⟨costRow η k d L * (1-rate η σ k)⁻¹ * C,by unfold costRow; positivity,?_⟩
  filter_upwards [h,hw.pos] with s hs hp u B hu t hi
  rw [motion_in out _ _ _ _ _ hi,← Finset.sum_sub_distrib,
    mul_assoc (costRow η k d L * (1-rate η σ k)⁻¹) C]
  have h₃ := partial_cost out hγ hη hρ.1 hr hσ.1 hk d L hc t (depth w (b s) s)
    (a := fun j => traceAt T s (m s) 0 t j 0 - Boundary.level _ j (K s))
    (mul_nonneg hC hp.le) (fun j hj => hs t j hi hj) hu
  simpa only [map_sub,smul_sub,_root_.sub_apply,anchor] using h₃

end

section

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

variable (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)

def total (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (a : Table.Map (P × ℕ)) (u : ℤ → E) (t : ℤ) : E :=
  ∑' j, anchor out k d L c a u t j

def factor (η : ℝ) (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) :=
  costRow η k d L * (1-rate η 1 k)⁻¹

theorem factor_nonneg (hη : 0 < η) (hk : 1/2 < η^k) : 0 ≤ factor η k d L := by
  have ht := sub_pos.mpr (rate_lt (show 1/2 < 1*η^k by rwa [one_mul])).2
  unfold factor costRow
  positivity

theorem anchor_bound (hη : η ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Table.Map (P × ℕ)) (hu : Rated η u B)
    (t : ℤ) (j : ℕ) :
    ‖weight η t • anchor out k d L c a u t j‖ ≤ (costRow η k d L * ‖a‖ * B) * rate η 1 k ^ j := by
  have ha : Line.fee 1 1 t j * ‖Boundary.level P j a‖ ≤ ‖a‖ := by
    rw [Line.fee,one_pow,one_pow,one_mul,one_mul]
    exact ((Boundary.level P j).le_opNorm a).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Boundary.level_bound P j))
  rw [norm_smul,Real.norm_of_nonneg (weight_pos hη.1 t).le]
  exact (payment out hη.1 hη one_pos (one_mul η).symm.le one_pos
    (show 1/2 < 1*η^k by rwa [one_mul]) d L hc t j ha hu).trans_eq (by ring)

variable [CompleteSpace E]

theorem total_sum (hη : η ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Table.Map (P × ℕ)) (hu : Rated η u B)
    (t : ℤ) : HasSum (anchor out k d L c a u t) (total out k d L c a u t) := by
  have hr := rate_lt (show 1/2 < 1*η^k by rwa [one_mul])
  have hs : Summable (fun j => weight η t • anchor out k d L c a u t j) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (costRow η k d L * ‖a‖ * B))
      (anchor_bound out d L hη hk hc a hu t)
  have h := hs.const_smul (weight η t)⁻¹
  simp only [inv_smul_smul₀ (weight_pos hη.1 t).ne'] at h
  exact h.hasSum

theorem total_tail (hη : η ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Table.Map (P × ℕ)) (hu : Rated η u B)
    (t : ℤ) (J : ℕ) :
    weight η t * ‖total out k d L c a u t - ∑ j ∈ Finset.range J, anchor out k d L c a u t j‖ ≤
      factor η k d L * ‖a‖ * rate η 1 k ^ J * B := by
  have hr := rate_lt (show 1/2 < 1*η^k by rwa [one_mul])
  have ht := (total_sum out d L hη hk hc a hu t).const_smul (weight η t)
  rw [← Real.norm_of_nonneg (weight_pos hη.1 t).le,← norm_smul,smul_sub,Finset.smul_sum]
  exact (tail_price hr ht (anchor_bound out d L hη hk hc a hu t) J).trans_eq (by unfold factor; ring)

theorem total_bound (hη : η ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a : Table.Map (P × ℕ)) (hu : Rated η u B) :
    Rated η (total out k d L c a u) (factor η k d L * ‖a‖ * B) := by
  intro t
  simpa only [Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,mul_one] using
    total_tail out d L hη hk hc a hu t 0

theorem total_sub (hη : η ∈ Set.Ioc (0:ℝ) 1) (hk : 1/2 < η^k)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (a b : Table.Map (P × ℕ)) (hu : Rated η u B)
    (t : ℤ) :
    total out k d L c (a-b) u t = total out k d L c a u t - total out k d L c b u t := by
  refine (total_sum out d L hη hk hc (a-b) hu t).unique
    (((total_sum out d L hη hk hc a hu t).sub (total_sum out d L hη hk hc b hu t)).congr_fun
      fun j => ?_)
  rw [anchor,anchor,anchor,map_sub,map_sub,smul_sub,_root_.sub_apply]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
