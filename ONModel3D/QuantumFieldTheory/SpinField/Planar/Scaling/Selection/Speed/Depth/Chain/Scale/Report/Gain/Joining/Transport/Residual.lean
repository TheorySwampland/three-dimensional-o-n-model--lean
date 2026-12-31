module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Prediction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Flow
import Mathlib.Tactic.Abel

@[expose] public section

/-! Compare the three observed terms on the actual table. Transfer only their bounded target combination. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

variable {U Z : Hilbert q} {X : Hilbert q} {C F H L : ℝ}

theorem projected_error (hk : 0 < k) (he : 0 ≤ ε)
    (h : Near (table p hp (box r)) (table q hq (box r)) (ε^k))
    (hV : Moment (table p hp (box r)) k D
      (fun y => reading hp r (V+W) y - reading hq r X y))
    (hU : Moment (table p hp (box r)) k C
      (fun y => reading hp r V y - reading hq r U y))
    (hZ : Moment (table p hp (box r)) k F
      (fun y => reading hp r W y - reading hq r Z y))
    (hB : 0 ≤ B)
    (hx : ∀ y, |reading hq r X y| ≤ B)
    (hu : ∀ y, |reading hq r U y| ≤ H)
    (hz : ∀ y, |reading hq r Z y| ≤ L) (hh : 0 ≤ H) (hl : 0 ≤ L) :
    NormLE q k (2*(2*(C+F)+D)+(B+H+L)*ε) (lo hq r (X-U-Z)) := by
  have hm : Moment (table p hp (box r)) k (2*(2*(C+F)+D)) (reading hq r (X-U-Z)) := by
    refine ((hU.add hZ hk).sub hV hk).dom fun y => le_of_eq (congrArg abs ?_)
    simp only [reading,map_sub,map_add]
    ring
  have hb (y : Word A r) : |reading hq r (X-U-Z) y| ≤ B+H+L := by
    simp only [reading,map_sub]
    exact (abs_sub ..).trans (add_le_add
      ((abs_sub ..).trans (add_le_add (hx y) (hu y))) (hz y))
  rw [← expand_reading]
  exact (h.moment hk he (by positivity) hb hm).expand hk

theorem local_norm (hp : ∀ S x, 0 < entries p S x) (hk : 0 < k) (hB : 0 ≤ B)
    {f : Word A n → ℝ} (hf : ∀ y, |f y| ≤ B) :
    NormLE p k B ((Hilbert.tests p).expand (box n) f) :=
  (Moment.uniform (table p hp (box n)) k hB hf).expand hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end

/-! Above the observation box the next column has no new increments. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset MeasureTheory Reference
open Carrier Carrier.Balance
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {V W : Hilbert p} {n r k : ℕ} {Y d D B ε δ : ℝ}

open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Terminal (rule)

variable [Nonempty A] {m : ℕ} {K J : Channel (width m) A} {p' q' : Letters A}
    {hc : Meet.Mixing.Interior K} {hc' : Meet.Mixing.Interior J} {f : Word A n → ℝ}
    {hp' : ∀ S x, 0 < entries p' S x} {hq' : ∀ S x, 0 < entries q' S x}
    {hh : Homogeneous p} {h : Homogeneous q} {ht : K.push p = p'} {hu : J.push q = q'}

variable {g : Word A r → ℝ} {H C F : ℝ} {Z : Hilbert q}

theorem residual_norm (h : Homogeneous q) (hq : ∀ S x, 0 < entries q S x)
    (hu : J.push q = q) (hk : 0 < k)
    (hB : 0 ≤ B) (hf : ∀ y, |f y| ≤ B)
    (hH : 0 ≤ H) (hg : ∀ y, |g y| ≤ H) (hz : NormLE q k F Z) :
    NormLE q k (H+(box m).card*B+F)
      ((Hilbert.tests q).expand (box r) g -
       Carrier.advance h hq hu ((Hilbert.tests q).expand (box n) f) - Z) :=
  ((local_norm hq hk hH hg).sub ((local_norm hq hk hB hf).propagate h hq hu hk) hk).sub hz hk

omit [Nonempty A] in
theorem residual_increment (hk : 0 < k) {X U : Hilbert q} (hg : FixedOn hq n X)
    (hn : n ≤ r)
    (hu : NormLE q k C (lo hq (r+1) U - lo hq r U))
    (hz : NormLE q k F (lo hq (r+1) Z - lo hq r Z)) :
    NormLE q k (C+F) (lo hq (r+1) (X-U-Z) - lo hq r (X-U-Z)) := by
  have he : lo hq (r+1) (X-U-Z) - lo hq r (X-U-Z) =
      -((lo hq (r+1) U - lo hq r U) + (lo hq (r+1) Z - lo hq r Z)) := by
    simp only [map_sub,hg r hn,hg (r+1) (by omega)]
    abel
  rw [he]
  exact lp_neg (hu.add hz hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
