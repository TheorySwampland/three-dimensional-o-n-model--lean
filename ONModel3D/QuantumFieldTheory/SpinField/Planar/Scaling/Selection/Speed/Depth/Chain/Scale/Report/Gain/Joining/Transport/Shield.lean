module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Intermediate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
import Mathlib.Tactic.Positivity

@[expose] public section

/-! An input column in a finite private record predicts the actual channel advance after forgetting the private states. -/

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
open Meet.Reading (project)
open Meet.Terminal (rule)
open Critical.Cut (box_subset)

variable [Nonempty A] {m N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {f : Word A n → ℝ} {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {ρ : Tier.Route A (Word A m)} {c C : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem bundle_project (m : ℕ) (hn : n ≤ r) (f : Word A n → ℝ) :
    bundle m hn f = chunk m f ∘ project (box_subset hn) := by
  funext x
  obtain ⟨y,rfl⟩ := (group A r m).surjective x
  rw [Function.comp_apply,← crop_zero (box_subset hn),crop_group,bundle,chunk,
    Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine sum_congr rfl fun u _ => congrArg f (funext fun i => congrArg y (Subtype.ext ?_))
  exact (zero_add _).symm

theorem seen (t : Carrier.Balance.Track A ρ J b G) (hr : ρ.kernel = rule hc 0)
    (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (r : ℕ) :
    Image (tape (blockTable p hp m r) J) (table q hq (box r)) (terminal (b ∘ Prod.snd)) := by
  rw [← output_table hc hp hq ht,← hr]
  exact t.image _

def observe (U : Type) (m : ℕ) (hn : n ≤ r) (f : Word A n → ℝ)
    (x : Word (Word A m × U) r) := bundle m hn f (Prod.fst ∘ x)

theorem predict_observed (t : Carrier.Balance.Track A ρ J b G) (hr : ρ.kernel = rule hc 0)
    (hh : Homogeneous p) (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (ht : K.push p = q) (hn : n ≤ r) (f : Word A n → ℝ) :
    predictor (tape (blockTable p hp m r) J) (b ∘ Prod.snd) hq (observe U m hn f) =
      lo hq r (Carrier.advance hh hp ht ((Hilbert.tests p).expand (box n) f)) := by
  rw [← expand_reading,predictor]
  refine congrArg _ (funext fun y => ?_)
  obtain ⟨x,rfl⟩ := (seen t hr hp hq ht r).surj y
  rw [← (seen t hr hp hq ht r).expect,bundle_prediction hc hh hp hq ht hn,← hr]
  exact t.posterior (blockTable p hp m r) (bundle m hn f) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end

/-! A terminal shield controls the increments of the full channel posterior beyond the column support. -/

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
open Meet.Reading (project)
open Meet.Terminal (rule)
open Critical.Cut (box_subset)

variable [Nonempty A] {m N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {f : Word A n → ℝ} {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {ρ : Tier.Route A (Word A m)} {c C : ℝ}

theorem shield_increment (t : Carrier.Balance.Track A ρ J b G) (hr : ρ.kernel = rule hc 0)
    (hh : Homogeneous p) (hh' : Homogeneous q) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (ht : K.push p = q) (hk : 0 < k)
    (hn : n ≤ r) (hR : r ≤ N) (hB : 0 < B) (hf : ∀ y, |f y| ≤ B)
    (hC : 0 ≤ C)
    (hs : Carrier.Balance.Shield (tape (blockTable p hp m N) J)
      (b ∘ Prod.snd) n (box_subset hR) (C*exp (-(c*r)))) :
    NormLE q k (2*((box m).card*B)*((1+C)*exp (-(c/k*r))))
      (lo hq N (Carrier.advance hh hp ht ((Hilbert.tests p).expand (box n) f)) -
       lo hq r (Carrier.advance hh hp ht ((Hilbert.tests p).expand (box n) f))) := by
  have hw : StatisticalMechanics.move 0 (box r) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset hR
  have hi : StatisticalMechanics.move (-(0:Site)) (box r) ⊆ box r := by
    rw [neg_zero,Tier.move_zero]
  have h₀ : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  let g : Word (Word A m × U) n → ℝ := fun x => chunk m f (Prod.fst ∘ x)
  have he : observe U m hn f = g ∘ project (box_subset hn) := by
    funext y
    rw [observe,bundle_project]
    rfl
  have he' : observe U m (hn.trans hR) f = observe U m hn f ∘ crop hw := by
    rw [he,crop_zero (box_subset hR)]
    funext y
    rw [observe,bundle_project]
    rfl
  have hc₀ : 0 < ((box m).card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨0,box_subset (Nat.zero_le m) h₀⟩
  have hread := reads_center hw h₀ (box_subset hn) (m := n) (by omega) g
  rw [← he] at hread
  have ha := hs.project hk (by positivity) (root_decay hk hC c r)
    (history_crop hp hh hw J) (sees_crop (b ∘ Prod.snd) hw)
    (sees_center (b ∘ Prod.snd) hw hi (box_subset hR)) (mul_pos hc₀ hB)
    (f := observe U m hn f) (fun _ => bundle_bound m hn hf _) hread
  rw [← he'] at ha
  have hb := Image.align (seen t hr hp hq ht N) (seen t hr hp hq ht r) hh' hw hk ha
  simpa only [predict_observed t hr hh hp hq ht,Meet.Restart.Layer.translate_zero,
    ContinuousLinearMap.id_apply] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
