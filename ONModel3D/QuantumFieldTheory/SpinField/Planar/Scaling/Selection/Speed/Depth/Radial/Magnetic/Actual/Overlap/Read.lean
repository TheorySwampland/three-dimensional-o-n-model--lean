module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tail
import Mathlib.Tactic.Positivity

/-! Inserting a translation difference into the extensive energy
preserves the central coefficients and all local posterior tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}
open Actual.Update
open Actual.Update.Ring
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Reading.Orbit.Insertion (Degree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [Nonempty A] {z : Letters A} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {R : Route A (Word A m)} {L : Word A m → Law U} {b₀ : U → A}
    {G : Book (Word A m) U}
    (t : Track A R L b₀ G) (hR : R.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Filter NonGaussian
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {η ρ c C : ℝ}

def Near (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x) (V H : Layers A) (d k N : ℕ) (δ D ρ : ℝ) : Prop :=
  (∀ W : Layers A, Decays q (input d k) δ D W →
    Moment (table z hz (box N)) k (exp (-(ρ*N)))
      (fun x => Potential.mixed hc hq N d V W x - Potential.mixed hc hq N d H W x)) ∧
  ∀ n, Update.Ring.span d*n ≤ N → ∀ (hn : n ≤ N) (f : Word A n → ℝ),
    Moment (table q hq (box n)) (input d k) 1 f →
    Moment (table z hz (box N)) k (exp (-(ρ*N)))
      (fun x => posterior hc hq N d V (f ∘ extract hn) x -
        posterior hc hq N d H (f ∘ extract hn) x)

include t hR in
theorem near (a : Ready P m d k N δ D c C ρ) (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hc' : 0 < c) (hC : 0 ≤ C)
    (hd : Display (blockTable q hq m) L b₀ hz c C)
    (hV : Decays q (input d k) δ D V) (hH : Decays q (input d k) δ D H)
    (hb : 0 < b) (hM : M*exp (-(b*Update.Ring.start d N)) ≤ P.E)
    (hZ : Couple.Shifts hh (input d k) b M (summed q V - summed q H)) :
    Near hc hq hz V H d k N δ D ρ := by
  have hp := a.panel.lower (combine_mono m (by omega : N ≤ 2*N))
  have h₁ := a.shields hd hc' hC N
  have he : input d k = (P.reserve+1)*Fibre.order d k := by rw [input,a.exact]
  rw [he] at hV hH hZ
  have hZ' := hZ.mono (Nat.le_mul_of_pos_left _ (Nat.succ_pos P.reserve)) le_rfl le_rfl
  have hu : Update.Ring.start d N ≤ N := Nat.div_le_self ..
  have h₂ := fun {F : Word A (combine N m) → ℝ} {g : Word (Word A m × U) N → ℝ} =>
    Overlap.compare t hR hq hz hh ht hk hδ a.large hV hH hb hM a.tail a.guard
      (cover_start _ _) hp a.budget h₁ hZ' (F := F) (g := g)
  constructor
  · intro W hW
    rw [he] at hW
    exact (h₂ (cut_root hq L hh (Fibre.order_pos d (by omega : 0 < k)) hδ a.large hW
      a.tail hu hp) (root_read P W hu)).mono a.error
  intro n hn hn' f hf
  rw [he] at hf
  have hs : n ≤ Update.Ring.start d N := (Nat.le_div_iff_mul_le (span_pos d)).mpr (by rw [mul_comm]; exact hn)
  exact (h₂ (small_cut hq P hn' L hf) (small_read P hn' hs f)).mono a.error

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
