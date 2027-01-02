module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed displacement may charge a fixed number of extra periods per layer. A slightly smaller time loss leaves both the clock and the layer discount available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}
    {ρ σ : ℝ}

def Delay (e : ℤ → P → ℕ → ℤ) : Prop :=
  ∃ m k : ℕ, ∀ a p j, (e a p j).natAbs ≤ a.natAbs + m + k*j

omit [MeasurableSpace P] in
theorem Delay.add {e f : ℤ → P → ℕ → ℤ} (h : Delay e)
    (m k : ℕ) (hf : ∀ a p j, (f a p j).natAbs ≤ m + k*j) :
    Delay (fun a p j => e a p j + f a p j) := by
  obtain ⟨b,d,h⟩ := h
  refine ⟨b+m,d+k,fun a p j => ?_⟩
  exact (Int.natAbs_add_le _ _).trans
    ((Nat.add_le_add (h a p j) (hf a p j)).trans_eq (by ring))

omit [MeasurableSpace P] in
theorem Delay.price {e : ℤ → P → ℕ → ℤ} (h : Delay e)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hσ : σ ∈ Set.Ioo (0:ℝ) 1) :
    ∃ ξ ∈ Set.Ioo (0:ℝ) 1, ∃ C ≥ (0:ℝ), ∀ a p j, fee ρ σ a j ≤ C * ξ^(e a p j).natAbs := by
  obtain ⟨m,k,h⟩ := h
  have hu : Tendsto (fun x : ℝ => x^k) (𝓝[<] 1) (𝓝 1) := by
    have hx : Tendsto (fun x : ℝ => x^k) (𝓝 (1:ℝ)) (𝓝 ((1:ℝ)^k)) :=
      (continuous_id.pow k).continuousAt.tendsto
    rw [one_pow] at hx
    exact hx.mono_left nhdsWithin_le_nhds
  have hv : ∀ᶠ x : ℝ in 𝓝[<] 1, ρ < x := (eventually_gt_nhds hρ.2).filter_mono
    nhdsWithin_le_nhds
  obtain ⟨ξ,hξ₀,hξ,hξ₁⟩ := (hv.and ((hu.eventually (eventually_gt_nhds hσ.2)).and
    self_mem_nhdsWithin)).exists
  have hx : 0 < ξ := hρ.1.trans hξ₀
  have ht : ξ < 1 := hξ₁
  refine ⟨ξ,⟨hx,ht⟩,(ξ^m)⁻¹,(inv_pos.mpr (pow_pos hx _)).le,fun a p j => ?_⟩
  rw [le_inv_mul_iff₀ (pow_pos hx _)]
  refine le_trans ?_ (pow_le_pow_of_le_one hx.le ht.le (h a p j))
  rw [fee,add_comm a.natAbs m,pow_add,pow_add,pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ hρ.1.le hξ₀.le _)
      (pow_le_pow_left₀ hσ.1.le hξ.le _) (pow_nonneg hσ.1.le _)
        (pow_nonneg hx.le _)) (pow_nonneg hx.le _)

omit [MeasurableSpace P] in
theorem Delay.windowed {e : ℤ → P → ℕ → ℤ} (h : Delay e)
    (hw : PositiveScale l w) (B : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in l, ∀ (a : ℤ) (p : P) (j : ℕ),
      |(a:ℝ)| ≤ B * window w s → (j:ℝ) ≤ B * window w s →
      |(e a p j:ℝ)| ≤ C * window w s := by
  obtain ⟨m,k,h⟩ := h
  refine ⟨B+m+k*B,?_⟩
  filter_upwards [hw.large] with s hs a p j ha hj
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  refine (Nat.cast_le (α := ℝ) |>.mpr (h a p j)).trans ?_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  linarith only [ha,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

omit [MeasurableSpace P] in
theorem Delay.visible {e : ℤ → P → ℕ → ℤ} (h : Delay e)
    {J : ℕ → ℝ} (hw : PositiveScale l w) (hJ : Depth.Common l w J) (B : ℝ) :
    ∀ᶠ s in l, ∀ (a : ℤ) (p : P) (j : ℕ),
      |(a:ℝ)| ≤ B * window w s → (j:ℝ) ≤ B * window w s →
      ((e a p j).natAbs:ℝ) ≤ Meet.Weight.threshold w J s := by
  obtain ⟨m,k,h⟩ := h
  obtain ⟨d,hd⟩ := exists_nat_ge (B + m + k*B)
  filter_upwards [hw.large,(Contact.room hw hJ.nonneg hJ.room).graphs d] with s hs ht a p j ha hj
  refine (Nat.cast_le (α := ℝ) |>.mpr (h a p j)).trans ?_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hd (zero_le_one.trans hs)).trans ht)
  linarith only [ha,mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Line
end
