module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An operator in a transverse half-plane separated from the stress
insertion may approach it in time without a loss in either product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "κ" => (fun a : ℝ => time hν (nested_le U hW) g.tends ((a:ℂ)*Complex.I))
local notation "N" => localNet hν (nested_le U hW) g.tends


namespace Rotation

open Selection.Network.Eliminate.Origin.Cap

local notation "V" => cellValue hW X

theorem separated (i j : Fin 3) {L : ℝ} (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ D : Set ℂ, IsOpen D → Bornology.IsBounded D →
      ((∀ y ∈ D, L ≤ y.re) ∨ (∀ y ∈ D, y.re ≤ -L) ∨ (∀ y ∈ D, L ≤ y.im) ∨ ∀ y ∈ D, y.im ≤ -L) →
      ∀ B ∈ N D, ∀ a ≥ L, ∀ c ≥ L, ∀ s > (0:ℝ),
        ‖κ a * B * V i j s c‖ ≤ C*‖B‖ ∧ ‖V i j a s * B * κ c‖ ≤ C*‖B‖ := by
  obtain ⟨C,hC,h⟩ := net_bound hν hW g.tends Current.bounded_twist
  obtain ⟨A,Q,hA,hQ,hm⟩ := moving X (show 0 < L/128 by positivity)
  obtain ⟨M,hM,hb⟩ := Radial.Inversion.cell_bound hW X
  let R := L/8192
  have hR : 0 < R := by unfold R; positivity
  let Z := M*R^(-(3:ℝ))
  have hZ : 0 < Z := by unfold Z; positivity
  refine ⟨max (2*C*(A+Q)) Z,hZ.trans_le (le_max_right _ _),fun D hD hD' hd B hB a ha c hc s hs => ?_⟩
  have ha' := hL.trans_le ha
  have hc' := hL.trans_le hc
  rcases lt_or_ge s R with hs' | hs'
  · have h₁ := (cell_limit hW X i j hs hc').const_mul (κ a * B)
    have h₂ := ((cell_limit hW X i j ha' hs).mul_const B).mul_const (κ c)
    have hsmall : s < L/128/64 := by unfold R at hs'; linarith only [hs']
    have h₃ := hm i j hs hsmall
    have h₄ : ∀ᶠ e : ℝ in 𝓝[>] 0,
        ‖κ a * B * g.op hW g.cell (Traction.scaled X.Δ e (X.table i j)) s c‖ ≤
          2*C*(A+Q)*‖B‖ ∧
        ‖g.op hW g.cell (Traction.scaled X.Δ e (X.table i j)) a s * B * κ c‖ ≤
          2*C*(A+Q)*‖B‖ := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < s/128 by positivity),h₃] with e he he'
      have he₀ := he.1
      have he₁ : 32*(3*e) < s := by linarith only [he.2,hs]
      have he₂ : 16*(3*e) < s := by linarith only [he₁,he₀]
      rw [point_eq hW X i j he₀ he₂ (by linarith only [he₂,hsmall,hc,hL]),
        point_eq hW X i j he₀ (by linarith only [he₂,hsmall,ha,hL]) he₂]
      exact h _ a s c (L/128) L A Q _ D (by positivity) he₁ (by linarith only [he₁,hsmall,hs])
        (by linarith only [ha,hL]) (by linarith only [hc,hL]) (by linarith only [hL])
        hA.le hQ.le (he' he₀) hD hD' hd B hB
    have h₅ := mul_le_mul_of_nonneg_right (le_max_left (2*C*(A+Q)) Z) (norm_nonneg B)
    exact ⟨(le_of_tendsto h₁.norm (h₄.mono fun _ h => h.1)).trans h₅,
      (le_of_tendsto h₂.norm (h₄.mono fun _ h => h.2)).trans h₅⟩
  · have hκ (z : ℝ) (hz : 0 < z) : ‖κ z‖ ≤ 1 :=
      time_norm hν (nested_le U hW) g.tends (by simpa using hz.le)
    have h₁ : ‖V i j s c‖ ≤ Z := hb i j hR hs' (by unfold R; linarith only [hc,hL])
    have h₂ : ‖V i j a s‖ ≤ Z := hb i j hR (by unfold R; linarith only [ha,hL]) hs'
    have h₃ := mul_le_mul_of_nonneg_right (le_max_right (2*C*(A+Q)) Z) (norm_nonneg B)
    constructor
    · refine (norm_mul_le _ _).trans ((mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hκ a ha') (norm_nonneg B)))
        h₁ (norm_nonneg _) (by positivity)).trans ?_)
      rw [one_mul,mul_comm]
      exact h₃
    · refine (norm_mul_le _ _).trans ((mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg B)))
        (hκ c hc') (norm_nonneg _) (by positivity)).trans ?_)
      rw [mul_one]
      exact h₃

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
