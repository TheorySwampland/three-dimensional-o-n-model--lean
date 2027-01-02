module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Truncated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Tail
import Mathlib.Tactic.Positivity

/-! The operator tail and the time tail are controlled independently. At each order both become smaller than every power of the speed outside a fixed window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Finset Network Resolve Meet Selection.Path Selection.Path.Series
open Move Secant
open Shell (jump)
open PowerSeries (coeff)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

variable {A : Family ℕ X (Table.Map (Line.Index P))} {T : Line.Trace X P}
    {Y : Family ℕ X (Both (D →L[ℝ] E))}

theorem outside (hw : PositiveScale l w) (hγ : γ ∈ Set.Ioo (0:ℝ) η)
    (hy : BoundedCoeff l Y) (n M : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ x : X, ∀ t : ℤ, B * window w s < |(t:ℝ)| →
      ‖branch t (Move.read (reduce γ η) Y s n (fun _ => x))‖ ≤ w s ^ M * ‖x‖^n := by
  obtain ⟨a,ha,h⟩ := uniform_coeff hy
  have he := hγ.1.trans hγ.2
  have hb : γ/η ∈ Set.Ioo (0:ℝ) 1 := ⟨div_pos hγ.1 he,(div_lt_one he).mpr hγ.2⟩
  filter_upwards [cutoff hw hb (ha n).le M] with B hB
  filter_upwards [hB,h n] with s hs hy' x t ht
  refine (reduce_cost hγ (Y s n (fun _ => x)) t).trans ?_
  refine (mul_le_mul_of_nonneg_left (hy' x) (weight_pos hb.1 t).le).trans ?_
  rw [← mul_assoc,mul_comm (weight _ _)]
  exact mul_le_mul_of_nonneg_right (hs t.natAbs (by simpa using ht.le)) (by positivity)

theorem accurate [Fintype P] [DiscreteMeasurableSpace P] [CompleteSpace E]
    (hw : PositiveScale l w) (hρ : 0 < ρ) (hη : η ∈ Set.Ioc (0:ℝ) 1)
    (hσ : 0 < σ) (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η)) (hk : 1/2 < σ*η^k)
    (out : Bool) (d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E)
    (hc : ∀ j, |c j| ≤ (1/2:ℝ)^j) (ha : BoundedCoeff l A) (hA : Line.Reads l w ρ σ A T)
    (hy : BoundedCoeff l Y) (n M : ℕ) :
    ∀ᶠ B : ℝ in atTop, ∀ᶠ s in l, ∀ m ≥ n, ∀ x : X, ∀ t : ℤ, |(t:ℝ)| ≤ B * window w s →
      ‖branch t (Move.read (reduce γ (ρ*η)) (Series.product (live D η σ out k d L c)
        A Y) s n (fun _ => x)) -
        weight γ t • finiteRow η out k d L c T Y s m n x t ⌈B * window w s⌉₊‖ ≤
        w s ^ M * ‖x‖^n := by
  have hr := rate_lt hk
  have hq : 0 ≤ costRow η k d L :=
    mul_nonneg (inv_nonneg.mpr (pow_pos (pow_pos hη.1 _) _).le) (norm_nonneg L)
  obtain ⟨C,hC,hp⟩ := product_tail hq hr (live_sum (D := D) hη hσ hk out d L hc)
    (row_bound hη hσ out k d L hc) ha hy n
  filter_upwards [cutoff hw hr hC M] with B hB
  filter_upwards [hB,hp,truncated hρ hη hσ hγ out k d L c hA Y B] with s hs hp' he m hm x t ht
  rw [← he m n hm x t ht]
  let J := ⌈B * window w s⌉₊
  let U := live D η σ out k d L c
  let V := ∑ j ∈ range J, row D η σ out k d L c j
  change ‖branch t (reduce γ (ρ*η) (Series.product U A Y s n (fun _ => x))) -
    branch t (reduce γ (ρ*η) (Series.product V A Y s n (fun _ => x)))‖ ≤ _
  rw [← map_sub,← map_sub]
  have h₁ := hγ.1.trans hγ.2
  have hr' : γ/(ρ*η) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hγ.1 h₁,(div_lt_one h₁).mpr hγ.2⟩
  refine (reduce_cost hγ _ t).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ hr'.1.le hr'.2.le)).trans ((hp' x J).trans ?_))
  exact mul_le_mul_of_nonneg_right (hs J (Nat.le_ceil _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
