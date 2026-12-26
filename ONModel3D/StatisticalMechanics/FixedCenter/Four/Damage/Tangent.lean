module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage.Definition

/-! A lower bound for the tilted partition from the old expected edge
counts. The comparison uses only a multiplicative lower bound on the
new couplings and is valid on faces with zero couplings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage

open Finset Four.Stream
open Leaf (Side)
open Five.Angular (Z F)
open Moderate.Exchange (tableGain)

variable {N : ℕ+} {V E : Type} {m : ℕ} {C R s : ℝ} {I : Finset E}

open PhaseDiagram
open Five.Angular (atom rate Flow)

variable [Fintype E] {J K : E → ℝ}

theorem atom_mono (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (h : ∀ e, J e ≤ K e)
    (t : E → ℝ) (n : Flow E) : atom u v J t n ≤ atom u v K t n := by
  unfold atom XY.Current.sector
  split
  · have hr (a : E × Bool) : 0 ≤ rate J t a :=
      mul_nonneg (div_nonneg (hJ _) zero_le_two) (Real.exp_pos _).le
    have hm (a : E × Bool) : rate J t a ≤ rate K t a :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (h _) zero_le_two) (Real.exp_pos _).le
    exact prod_le_prod₀ (fun a _ => div_nonneg (pow_nonneg (hr a) _) (by positivity))
      fun a _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ (hr a) (hm a) _) (by positivity)
  · exact le_rfl

variable [Fintype V] [DecidableEq V]

theorem tangent (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hK : ∀ e, 0 ≤ K e)
    (t r : E → ℝ) (h : ∀ e, J e * Real.exp (-(r e)) ≤ K e) :
    F u v J t 1 - F u v K t 1 ≤ ∑ e, Arrow.mean u v J t e * r e := by
  let d := F u v J t 1 - F u v K t 1
  have hx : Real.exp d * Z u v K t 1 = Z u v J t 1 := by
    unfold d F
    rw [Real.exp_sub, Real.exp_log (Arrow.Z_pos _ _ hJ _), Real.exp_log (Arrow.Z_pos _ _ hK _),
      div_mul_cancel₀ _ (Arrow.Z_pos _ _ hK _).ne']
  have hs := ((Arrow.hasSum_atom u v J t).mul_left (d+1)).sub
    ((Arrow.moment_load u v hJ t r).atom_sum hJ)
  have ht := (Arrow.hasSum_atom u v K t).mul_left (Real.exp d)
  rw [hx] at ht
  have he := hasSum_le (hf := hs) (hg := ht) (fun n => by
    have hm := atom_mono u v (Arrow.scale_nonneg hJ r (-1)) (K := K)
      (fun e => by simpa only [Arrow.scale, neg_one_mul] using h e) t n
    rw [Arrow.atom_scale, neg_one_mul] at hm
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d + -Arrow.load r n))
      (Arrow.atom_nonneg u v hJ t n)
    rw [Real.exp_add] at h₁
    linarith only [h₁, mul_le_mul_of_nonneg_left hm (Real.exp_pos d).le])
  rw [Arrow.avg_load u v hJ] at he
  refine le_of_mul_le_mul_right ?_ (Arrow.Z_pos u v hJ t)
  change d * _ ≤ _
  linarith only [he]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Damage
end
