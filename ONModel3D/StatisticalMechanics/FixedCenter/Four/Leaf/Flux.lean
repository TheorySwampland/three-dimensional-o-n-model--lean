module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Mean

/-! Differentiation of the radial flux. The cancellation of the mixed
covariances reduces the forward equation to one scalar identity per leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

private theorem flux_identity {a r s K C X Y : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : Y-X = (r/s)^2 - (a*r)^2 - C^2 + K^2) :
    ((Y / r - X / r) * (2*r) - (C-K)*(2*1)) / (2*r)^2 -
        (1 * (2*s) - r*0) / (2*s)^2 =
      (rate a s r - C / s) -
        ((1+K+C)/r - r/s) * ((C-K)/(2*r) - r/(2*s)) := by
  rw [← sub_div, h]
  unfold rate
  field_simp
  ring

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

theorem partial_flux (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    HasPartial (fun R => flux u v α t s R i)
      (timeRate u v α t s T i - spaceRate u v α t s T i * flux u v α t s T i) T i := by
  have hr := partial_coordinate T i
  have he := ((partial_C u v ha t hs hT i).sub (partial_K u v ha t hs hT i)).div
    (hr.const_mul 2) (mul_pos zero_lt_two (hT i)).ne'
  have hh := hr.div (partial_const (2*s) T i) (mul_pos zero_lt_two hs).ne'
  exact (he.sub hh).value (flux_identity (hT i) hs (response_diff u v ha t hs hT i))

theorem partial_flow (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    HasPartial (fun R => density u v α t s R * flux u v α t s R i)
      (density u v α t s T * timeRate u v α t s T i) T i := by
  refine ((partial_density u v ha t hs hT i).mul (partial_flux u v ha t hs hT i)).value ?_
  ring

omit [Fintype E] in
theorem HasPartial.self {f : (Side E → ℝ) → ℝ} {a : ℝ} (hf : HasPartial f a T i) :
    HasPartial f (partialD f T i) T i := hf.value hf.eq.symm

theorem partial_transport (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    let f := fun R => density u v α t s R * drift u v α t s R i
    HasPartial f (partialD f T i) T i :=
  ((partial_density u v ha t hs hT i).mul (partial_drift u v ha t hs hT i)).self

theorem second_density (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    HasPartial (fun R => partialD (density u v α t s) R i)
      (2 * (density u v α t s T * timeRate u v α t s T i +
        partialD (fun R => density u v α t s R * drift u v α t s R i) T i)) T i := by
  have hh := (partial_flow u v ha t hs hT i).add (partial_transport u v ha t hs hT i)
  refine (hh.const_mul 2).congr hT fun R hR => ?_
  rw [flux_density u v ha t hs hR]
  ring

theorem leaf_equation (u v : E → V) (ha : 0 ≤ α) (t : E → ℝ)
    (hs : 0 < s) (hT : Pos T) (i : Side E) :
    density u v α t s T * timeRate u v α t s T i =
      1/2 * secondD (density u v α t s) T i -
        partialD (fun R => density u v α t s R * drift u v α t s R i) T i := by
  rw [secondD, (second_density u v ha t hs hT i).eq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
