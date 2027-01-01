module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Apply finite response comparison with the extra exterior energy
retained on every deleted panel. -/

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

theorem large (m : ℕ) (hr : 16 ≤ s) (hs : cover d s ≤ N) :
    combine (7*radius s d) m + s + 1 ≤ 3*combine N m/4 := by
  have ha := radius_le s d
  unfold cover at hs
  have h₁ := Nat.mul_le_mul_right (width m) hs
  have h₂ := Nat.le_mul_of_pos_right (radius s d)
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  rw [mul_assoc] at h₁
  have h₃ := Nat.le_mul_of_pos_left (width m) (by omega : 0 < radius s d)
  unfold combine
  rw [mul_assoc]
  unfold width at *
  omega

include t hR in
theorem compare (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hD : D ≤ P.H)
    (hV : Decays q ((P.reserve+1)*Fibre.order d k) δ D V)
    (hH : Decays q ((P.reserve+1)*Fibre.order d k) δ D H)
    (hb : 0 < b) (hM : M*exp (-(b*s)) ≤ P.E) (he : exp (-(δ*s)) ≤ P.E)
    (hr : 16 ≤ s) (hs : cover d s ≤ N)
    (hN : Within P (combine N m)) (hc₀ : Fibre.Budget P d)
    (h₁ : Shields P (b₀ ∘ Prod.snd) (record hq L N) d k s)
    (hZ : Couple.Shifts hh (Fibre.order d k) b M (summed q V - summed q H))
    {F : Word A (combine N m) → ℝ}
    {g : Word (Word A m × U) N → ℝ}
    (hF : Fibre.Cut P (record hq L N) (Fibre.order d k) (F ∘ Fibre.fine) g)
    (hg : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) g) :
    Moment (table z hz (box N)) k (P.err (Fibre.exponent d+5))
      (fun x => vary hc hq N d (fun _ => V) F x -
        vary hc hq N d (fun _ => H) F x) := by
  have hk' : 0 < k := by omega
  have ho : 2 ≤ Fibre.order d k := by
    rw [fibre_order]
    exact hk.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^d)).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have hr' : s ≤ combine N m/16 := by
    have := radius_le s d
    have := le_combine N m
    unfold cover at hs
    omega
  obtain ⟨J,hJ,hB,hE⟩ := exterior hq ho hδ hD hV hH hb hM he
    (by omega) hN (large m hr hs) hr' hZ
  have hA : Fibre.Cut P (record hq L N) (Fibre.order d k) (energy V (combine N m) ∘ Fibre.fine)
      (panel P H s (∅ : Finset (Fin (d+1))) + J ∘ Fibre.fine) := by
    refine ⟨fun x => ?_,?_⟩
    · rw [Pi.add_apply,Update.Ring.empty P H d hr']
      exact (abs_add_le ..).trans ((add_le_add (energy_bound hN H s _) (hB _)).trans
        (le_trans (by linarith only) (P.increase (show (3:ℝ) ≤ 256 by norm_num) 4)))
    simp only [Pi.add_apply,Update.Ring.empty P H d hr',Function.comp_apply]
    exact ((marginal hq L N).moment _).mpr hE
  have hG := cut_panel hq L hh (by omega : 0 < Fibre.order d k) hδ hD hH he hr' hN d
  have hI : Image (record hq L N) (record hq L N) id := Image.of_mean fun _ => rfl
  have hu := hc₀.compare hk' hI (b := b₀ ∘ Prod.snd) (fun _ _ e => e)
    ((degree P H s m N d U).add (Degree.const _ (J ∘ Fibre.fine))) (degree P H s m N d U)
    hA hG hF hF (split_wall H hr hs hN h₁ hJ hB hg)
  have hi := t.image (blockTable q hq m N)
  rw [block_output hR hq hz ht] at hi
  rw [← hi.moment]
  refine hu.dom fun x => le_of_eq (congrArg abs ?_)
  simp only [id_eq,read_fibre t hR hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
