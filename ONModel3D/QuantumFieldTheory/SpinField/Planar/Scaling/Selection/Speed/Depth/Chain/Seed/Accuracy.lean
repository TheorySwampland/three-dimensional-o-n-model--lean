module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Entrance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Changing to the fixed probe multiple at a common moving depth
costs less than any power of the visit scale at either endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}


open Asymptotics Reference
open Thermal.Exclusion.Wall.Prediction (pin)
open Meet.Weight (actual)
variable [MeasurableSingletonClass A] {l : Filter ℕ} {w D : ℕ → ℝ}
    {p : RealTest} {c : Spacing}
    (u : Rule hν hS h hψ freq δ τ g m z t)
    (hδ : 0 < δ) (hτ : τ ≤ δ/2)
    (hw : Meet.PositiveScale l w) (hc : Common l w D)
    (ha : ∀ᶠ n in l, accepted ν g m z t L n)
    (hs : Tendsto (ratio hν S p c ∘ radius m L) l (𝓝 1))
include u hδ hτ hw hc ha hs

theorem accuracy (j N : ℕ) (v : Word (A × Tag.Bits) N) (s : ℕ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let Y := initial ν S (scale ν S p c) (Tagged.reader h ψ freq) m L
    (fun n => entries (letters hν S h ψ freq g m z t L (n+j)) (box N) v -
      entries (fresh K Y (actual w D n) (n+j)) (box N) v) =O[l] fun n => w n^s := by
  intro K Y
  let X := initial ν S (boxUnit hν) (Tagged.reader h ψ freq) m L
  have h₁ := u.fresh_accuracy hw hc ha j N v s
  suffices (fun n => entries (fresh K X (actual w D n) (n+j)) (box N) v -
      entries (fresh K Y (actual w D n) (n+j)) (box N) v) =O[l] fun n => w n^s by
    exact (h₁.add this).congr_left fun n => sub_add_sub_cancel _ _ _
  obtain ⟨H,hH,hpin⟩ := pin Current.bounded_twist
  let r₀ := δ/2 / Real.sqrt H
  have hr : 0 < r₀ := by unfold r₀; positivity
  have hδ' : Real.sqrt H * r₀ ≤ δ/2 := by
    rw [mul_comm,show r₀ * Real.sqrt H = δ/2 from div_mul_cancel₀ _ (Real.sqrt_pos.mpr hH).ne']
  obtain ⟨C,_,hC⟩ := unit_error hν hS h hψ freq
  have hlag := hs.comp (lag hw hc j)
  have he := ((hlag.sub_const 1).pow 2).const_mul C
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero] at he
  refine IsBigO.trans ?_ (hc.error hw (Real.log_pos one_lt_two) s)
  apply IsBigO.of_bound ((box N).card * Real.sqrt H * r₀)
  filter_upwards [segment hw hc ha j,he.eventually_le_const (sq_pos_of_pos hr)] with n hn hinit
  let k := actual w D n
  have hkn : k ≤ n+j := hn.1.trans (Nat.le_add_right _ _)
  have hb := entrance u hH hpin hr.le hδ' hτ (b := scale ν S p c)
    (L := L) (a := n+j-k) (k := k)
    ((hC _ _).trans hinit)
    (fun i hi hi' => hn.2 i hi (by omega)) N v
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_pos _).le,neg_mul,Real.exp_neg,
    mul_comm (Real.log 2),Real.exp_natCast_mul,Real.exp_log two_pos,← inv_pow,mul_assoc]
  simpa only [fresh,k,K,X,Y,one_div] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
