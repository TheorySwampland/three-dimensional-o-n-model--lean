module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Compare

/-! Restart the true letter law at the common depth before any fixed
forward offset. The whole comparison interval stays accepted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Reference
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open Thermal.Exclusion.Wall.Prediction (pin)
open Asymptotics
open Meet (PositiveScale)
open Meet.Weight (actual)
open scoped Classical

def fresh {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} (K : Channel b A) (Y : ℕ → Letters A) (k n : ℕ) : Letters A :=
  K.push^[k] (Y (n-k))

private theorem actual_pos {l : Filter ℕ} {w D : ℕ → ℝ}
    (hw : PositiveScale l w) (hc : Common l w D) :
    ∀ᶠ n in l, 1 ≤ actual w D n := by
  obtain ⟨h₁,h₂,_⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [(h₁.trans h₂).bound zero_lt_one,hw.large] with n hn hw'
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  exact Nat.one_le_cast.mp (hw'.trans ((le_abs_self _).trans hn))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}

theorem Rule.fresh_accuracy (u : Rule hν hS h hψ freq δ τ g m z t)
    {l : Filter ℕ} {w D : ℕ → ℝ} (hw : PositiveScale l w)
    (hc : Common l w D) (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (j N : ℕ) (v : Word (A × Tag.Bits) N) (p : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
    (fun n => entries (letters hν S h ψ freq g m z t L (n+j)) (box N) v -
      entries (fresh K Y (actual w D n) (n+j)) (box N) v) =O[l] fun n => w n^p := by
  intro K Y
  obtain ⟨C,hC,hpin⟩ := pin Current.bounded_twist
  refine IsBigO.trans ?_ (hc.error hw (Real.log_pos one_lt_two) p)
  apply IsBigO.of_bound ((box N).card * Real.sqrt C * 2)
  filter_upwards [hc.contains hw ha (j+1), actual_pos hw hc] with n hr hk
  let k := actual w D n
  have ht : (j+1)*k < reach (accepted ν g m z t L) n := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact hr
  have hl : k ≤ (j+1)*k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ j+1 by omega)
  have hj : j+1 ≤ (j+1)*k := by
    simpa only [mul_one] using Nat.mul_le_mul_left (j+1) hk
  have hkn : k ≤ n := hl.trans (ht.le.trans (reach_le_index _ _))
  have hjk : k ≤ n+j := hkn.trans (Nat.le_add_right _ _)
  have hs (i : ℕ) (hi : n+j-k ≤ i) (hi' : i < n+j-k+k) : accepted ν g m z t L i := by
    apply inside (n := n)
    refine lt_of_le_of_lt ?_ ht
    rw [Nat.sub_add_cancel hjk] at hi'
    unfold Nat.dist
    omega
  have hb := u.bound hC hpin (a := n+j-k) (k := k) hs N v
  rw [Nat.sub_add_cancel hjk] at hb
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,
    mul_comm (Real.log 2),Real.exp_natCast_mul,Real.exp_log two_pos,← inv_pow,mul_assoc]
  simpa only [fresh,k,K,Y,Tagged.allowance,one_div] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
end
