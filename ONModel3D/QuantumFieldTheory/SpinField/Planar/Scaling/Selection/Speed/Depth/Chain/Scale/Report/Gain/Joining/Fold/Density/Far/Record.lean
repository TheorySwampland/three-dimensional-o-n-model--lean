module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Ready

/-! Read the two perturbed responses on the physical block record and its measured output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

def Away (m N s : ℕ) (G : Word A (combine N m) → ℝ) :=
  ReadsOn (fun j : ↥(box (combine N m)) => j.val ∉ box (combine (s/2) m)) G

theorem exterior {Z : Type} (b : Word A m × U → Z) (hg : Away m N s G)
    (hs : cover d r ≤ s) (i : Fin (d+1)) :
    Exterior b (7*radius r i.val) (G ∘ Fibre.fine) := by
  intro x y _ he
  have hl := radius_mono r (Nat.le_of_lt_succ i.isLt)
  unfold cover at hs
  refine hg _ _ (ungroup_agrees ?_)
  intro j hj
  exact congrArg Prod.fst (he j fun h => hj (box_subset (by omega :
    7*radius r i.val - 4 ≤ s/2) h))

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {K : Channel (width m) A}

def row (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (N d : ℕ) (E F : Word A (combine N m) → ℝ) (z : Word A N) :=
  coeff d (Meet.Taylor.response
    ((table q hq (box (combine N m))).posterior (kernel (Meet.Terminal.support hc N)) z) E F)

variable [Nonempty A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {z : Letters A} {hc : Meet.Mixing.Interior K}
    {T : Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {B : Book (Word A m) U}
    (t : Track A T J b B) (ht : T.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

include t ht in
theorem compare_size (H : Layers A) {L : ℕ} (a : Ready P L d k s δ D c C ρ)
    (hb : Display (blockTable q hq m) J b hz c C)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hf : Decays q (input d k) δ D H)
    (hs : s ≤ N) (hN : combine N m ≤ combine (2*s) L) (hn : n ≤ N) (hr : n ≤ Actual.Update.Ring.start d s)
    (hg : Away m N s G)
    (hG : Moment (table q hq (box (combine N m))) (input d k) D G)
    (hF : Moment (table q hq (box n)) (input d k) 1 f) :
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (row hc hq N d (energy H (combine N m) + G) (f ∘ extract (hn.trans (le_combine ..))) -
        row hc hq N d (energy H (combine N m)) (f ∘ extract (hn.trans (le_combine ..)))) := by
  have hv := a.panel.lower hN
  have h₀ := cover_start d s
  have hx : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [hx] at hf hG hF
  have hsh (i : Fin (d+1)) := hb.annuli hc' hC a.guard a.shield d N i.val
    (Nat.le_of_lt_succ i.isLt)
  have hi := t.image (blockTable q hq m N)
  rw [block_output ht hq hz hp] at hi
  rw [← hi.moment]
  have hv' : Actual.Update.Ring.start d s ≤ combine N m/16 := by
    have hh' := radius_le (Actual.Update.Ring.start d s) d
    have hh'' := (h₀.trans hs).trans (le_combine N m)
    unfold cover at hh''
    omega
  have hE := energy_error hq hh (Fibre.order_pos d hk) hd a.large hf a.tail hv
  have hV := ((marginal hq J N).moment _).mpr (hG.mono (show D ≤ P.H^1 by rw [pow_one]; exact a.large))
  have hE' := ((marginal hq J N).moment _).mpr hE
  let R := (∅ : Finset (Fin (d+1)))
  have he : Moment (Actual.Update.Ring.record hq J N) (Fibre.order d k) (P.err 3)
      (fun x => (energy H (combine N m) ∘ Fibre.fine) x -
        panel P H (Actual.Update.Ring.start d s) R x) := by
    simp only [R,Actual.Update.Ring.empty P H d hv']
    exact hE'
  have h := restore H hk a.guard h₀ hs hv a.budget hsh (small_read P hn hr f)
    (small_cut hq P hn J hF) he (exterior _ hg h₀) hV
  refine (h.mono a.error).dom fun x => le_of_eq (congrArg abs ?_)
  let E := energy H (combine N m)
  let F := f ∘ extract (hn.trans (le_combine N m))
  exact congrArg₂ (· - ·) (Fibre.transport (Fibre.read t ht hq x) (E+G) F d).symm
    (Fibre.transport (Fibre.read t ht hq x) E F d).symm

include t ht in
theorem compare_record (H : Layers A) (a : Ready P (8*(m+1)) d k s δ D c C ρ)
    (hb : Display (blockTable q hq m) J b hz c C)
    (hh : Homogeneous q) (hp : K.push q = z)
    (hk : 0 < k) (hd : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hf : Decays q (input d k) δ D H)
    (hs : s ≤ N) (hN : N ≤ 16*s) (hn : n ≤ N) (hr : n ≤ Actual.Update.Ring.start d s)
    (hg : Away m N s G)
    (hG : Moment (table q hq (box (combine N m))) (input d k) D G)
    (hF : Moment (table q hq (box n)) (input d k) 1 f) :
    Moment (table z hz (box N)) k (exp (-(ρ*s)))
      (row hc hq N d (energy H (combine N m) + G) (f ∘ extract (hn.trans (le_combine ..))) -
        row hc hq N d (energy H (combine N m)) (f ∘ extract (hn.trans (le_combine ..)))) :=
  compare_size t ht hq hz H a hb hh hp hk hd hc' hC hf hs
    (Actual.Ancestor.Marginal.Trim.clearance m hN) hn hr hg hG hF

theorem clearance (m b : ℕ) (h : N ≤ b*s) :
    combine N m ≤ combine (2*s) (m+b*width m) := by
  have hw : b*width m ≤ width (m+b*width m) := by
    unfold width
    omega
  have h₁ := Nat.mul_le_mul_right (width m) h
  rw [mul_comm b s,mul_assoc] at h₁
  exact Nat.add_le_add (h₁.trans (Nat.mul_le_mul (by omega : s ≤ 2*s) hw))
    (Nat.le_add_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
