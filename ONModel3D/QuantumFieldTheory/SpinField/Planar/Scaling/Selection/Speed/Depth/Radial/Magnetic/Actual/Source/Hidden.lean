module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Record
import Mathlib.Tactic.Positivity

/-! The cost of the coefficient at any lag is at most exponential in
the lag times the original first absolute moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source

open Finset MeasureTheory Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Chain.Scale.Report.Gain.Carrier.Spin

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {E : Type*} [NormedAddCommGroup E]
    {m q n : ℕ} {r v : ℕ → ℕ} {U : ℕ → E → Ω → ℝ} {P : ℕ → (Ω → ℝ) → E}
    {S : Set (Ω → ℝ)} {B C η : ℝ}
    (hs : Steps m q r r v) (hr : ∀ i < n, Removal S (r i) (v i) C η (U i) (P i))
    {a l : ℕ} {X Y : Ω → ℝ}

include hs hr in
private theorem supported (hX : IsBoundedObservable X) (hx : DependsOn X (box (r a) : Set Site))
    (hl : a+l ≤ n) :
    IsBoundedObservable (hiddenAt m r U P a X l) ∧
    DependsOn (hiddenAt m r U P a X l) (box (r (a+l)) : Set Site) := by
  induction l with
  | zero => exact ⟨hX,hx⟩
  | succ l ih =>
    obtain ⟨hb,hd⟩ := ih (by omega)
    let G := hiddenAt m r U P a X l
    let z := P (a+l) G
    have h := hr (a+l) (by omega)
    have hY : IsBoundedObservable fun σ => G σ-U (a+l) z σ := hb.sub (h.bounded z)
    have hYs : DependsOn (fun σ => G σ-U (a+l) z σ) (box (v (a+l)) : Set Site) :=
      fun σ τ e => congrArg₂ (· - ·) (hd.mono (Finset.coe_subset.mpr
        (Cut.box_subset (hs.larger _))) e) (h.support z e)
    have hG := gather_bounded (r (a+l)) m hY
    exact ⟨hG.gibbsAverage _,wall_support hG.1 (gather_support hYs (hs.inside _))
      (hs.positive _) le_rfl⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hB : 0 < B)
    (hc : ∀ i < n, Charge ν (r i) B (U i) (P i))

include hs hr hν hB hc in
theorem hidden_charge (hX : IsBoundedObservable X) (hx : DependsOn X (box (r a) : Set Site))
    (hY : IsBoundedObservable Y) (hy : DependsOn Y (box (r a) : Set Site)) (hl : a+l < n) :
    ‖P (a+l) (hiddenAt m r U P a X l)-P (a+l) (hiddenAt m r U P a Y l)‖ ≤
      B*(((box m).card*(1+B*B))^l*∫ σ, |X σ-Y σ| ∂ν.toMeasure) := by
  have hw (j : ℕ) (hj : a+j ≤ n) :
      ∫ σ, |hiddenAt m r U P a X j σ-hiddenAt m r U P a Y j σ| ∂ν.toMeasure ≤
        ((box m).card*(1+B*B))^j*∫ σ, |X σ-Y σ| ∂ν.toMeasure := by
    induction j with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ j ih =>
      obtain ⟨hb,hd⟩ := supported hs hr hX hx (l := j) (by omega)
      obtain ⟨hb',hd'⟩ := supported hs hr hY hy (l := j) (by omega)
      rw [pow_succ',mul_assoc]
      refine ((hc (a+j) (by omega)).step hν hB (hr (a+j) (by omega)).bounded
        hb hd hb' hd' (r (a+j)) m (r (a+j+1))).trans ?_
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
  obtain ⟨hb,hd⟩ := supported hs hr hX hx hl.le
  obtain ⟨hb',hd'⟩ := supported hs hr hY hy hl.le
  exact ((hc _ hl).coef hb hd hb' hd').trans (mul_le_mul_of_nonneg_left (hw l hl.le) hB.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source
