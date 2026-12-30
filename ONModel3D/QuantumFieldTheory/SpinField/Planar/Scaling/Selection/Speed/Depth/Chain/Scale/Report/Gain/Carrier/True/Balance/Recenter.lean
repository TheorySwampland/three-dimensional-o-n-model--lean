module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
import Mathlib.Tactic.Positivity

/-! Compute a pair of nearby schedule entries on a common smaller
word. The prediction on the larger word is their translate up to a small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Critical.Cut (box_subset)
open Real (exp)
open Meet.Reading (Hilbert project)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped)
open NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {m n N s k : ℕ} {u v z : Site} {ν : ProbabilityMeasure Ω}
    {κ δ d D c C M : ℝ} {p : Marginals F} {K : F → Law U} {b : U → A}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}

variable [Nonempty A] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {r : Route A F} {G : Book F U}

def price (p : Marginals F) (K : F → Law U) (b : U → A)
    (hq : ∀ S x, 0 < entries q S x) (G : Book F U)
    (μ ρ : Schedule) (N : ℕ) (u v : Site) : Hilbert q :=
  predictor (tape (p N) K) (b ∘ Prod.snd) hq (tile G (p N) μ ρ u v)

theorem center_window (hs : 16 ≤ s) (hN : 24*s ≤ N) (hN' : N ≤ 128*s) (hz : z ∈ box (2*s)) :
    Window N (4*s) (z+0) (StatisticalMechanics.move z (box (4*s))) := by
  refine ⟨by omega,by omega,by omega,?_,move_inside hz (by omega),.inl (by rw [add_zero]; rfl)⟩
  exact (mem_move _ _).mpr (Critical.mem_box_norm.mpr (by simp))

theorem Track.tile_center (t : Track A r K b G) (he : LocalEntries G (p N) K d D)
    (hp : Coherent p) (hk : 0 < k) (hD : 0 ≤ D) (hs : 16 ≤ s) (hN : 24*s ≤ N) (hN' : N ≤ 128*s)
    (hz : z ∈ box (2*s)) (hv : v ∈ box (2*s)) (hM : 0 ≤ M)
    (hb : ∀ x W S, |G (box N) (p N) x W S| ≤ M) (μ ρ : Schedule) :
    Moment (tape (p N) K) k (tileError k (4*s) M d D) (fun x =>
      tile G (p N) μ ρ z (z+v) x - tile G (p (4*s)) μ ρ 0 v
        (Balance.crop (move_inside hz (by omega : 2*s + 4*s ≤ N)) x)) := by
  have hw := center_window hs hN hN' hz
  have h₀ : (0:Site) ∈ box (4*s) := Critical.mem_box_norm.mpr (by simp)
  have hi := t.tile_near he hk hD hw (hp hw.2.2.2.2.1) h₀
    (box_subset (by omega : 2*s ≤ 4*s) hv) hM hb μ ρ
  simpa only [add_zero] using hi

def priceError (k s : ℕ) (M d D c C : ℝ) :=
  8*(4*M)*((1+C)*exp (-(c/k*s))) + 6*tileError k (4*s) M d D

theorem Track.recenter (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hs : 16 ≤ s) (hn : 24*s ≤ n) (hle : n ≤ N) (hN : N ≤ 128*s)
    (hz : z ∈ box (2*s)) (hv : v ∈ box (2*s)) (hw : StatisticalMechanics.move z (box n) ⊆ box N)
    (hM : 0 < M) (hb : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ M) (μ ρ : Schedule) :
    NormLE q k (priceError k s M d D c C) (price p K b hq G μ ρ N z (z+v) -
      translate hh z (price p K b hq G μ ρ n 0 v)) := by
  obtain ⟨hsh,hε⟩ := h.inner hc hC hk hs (hn.trans hle)
  let ha := box_subset (by omega : 4*s ≤ n)
  let g := tile G (p (4*s)) μ ρ 0 v
  have h₀ (j) : (0:Site) ∈ box j := Critical.mem_box_norm.mpr (by simp)
  have hg : ∀ x, |g x| ≤ 4*M := fun x => μ.cross_bound ρ (h₀ _)
    (box_subset (by omega : 2*s ≤ 4*s) hv) (hb _ (by omega : 4*s ≤ N) x _)
  have hx := t.tile_center (he N) h.consistent hk hD hs (hn.trans hle) hN
    hz hv hM.le (hb _ le_rfl) μ ρ
  have hy := t.tile_center (he n) h.consistent hk hD hs hn (hle.trans hN)
    (h₀ _) hv hM.le (hb _ hle) μ ρ
  have hu : Moment (tape (p n) K) k (tileError k (4*s) M d D) (fun x =>
      tile G (p n) μ ρ 0 v x - (g ∘ project ha) x) := by
    rw [← crop_zero ha]
    simpa only [zero_add,g,Function.comp_apply] using hy
  refine Image.align (h.send N) (h.send n) hh hw hk ?_
  exact hsh.compare hk (by positivity) hε ((h.consistent hw).tape_crop K)
    (move_inside (neg_inside hz) (by omega)) (by positivity : 0 < 4*M)
    (g := g ∘ project ha) (fun x => hg (project ha x)) (reads_center hw hz ha (by omega) g) hx hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
