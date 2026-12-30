module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Stationary
import Mathlib.Tactic.Positivity

/-! The stationary screening estimate can be used under the physical
law. The cost of changing the law is quadratic in the input distance. -/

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

open Real (exp)

variable {N s k : ℕ} {M d B D a : ℝ} {v : Site} {W : Finset Site} {μ : Schedule}

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

def screenCost (n k s : ℕ) (B M d a : ℝ) :=
  3 * ((1+4*B)*((1+n*M)*exp (-(d/k*s))) + 4*B*(2*a)^2)

theorem Track.receive (t : Track A r K b G) {p q : Law (Word F N)}
    (h : routeScreen μ N d M r p) (hw : Window N s v W) (hk : 0 < k) (hM : 0 ≤ M)
    (hc : Close p q k D a) (hB : 0 ≤ B) (hb : ∀ x W S, |G (box N) p x W S| ≤ B) :
    Moment (tape q K) k (screenCost r.length k s B M d a)
      (fun x => changeAt G μ p v x - localChange G μ p W v x) := by
  refine (t.local_moment h hw hk hM hB hb).cross (B := 4*B) ?_ (by positivity) (hc.tape K).right hk
  intro x
  have hv := hw.2.2.2.1
  have hn := hw.2.2.2.2.1 hv
  exact (abs_sub _ _).trans ((add_le_add (μ.change_bound hn (hb x (box N)))
    (μ.change_bound hv (hb x W))).trans_eq (by ring))

section
variable {m : ℕ} {p q : Letters A} {κ y : ℝ} {j R : ℕ}
    {J : Word A m → Law U} {r : Route A (Word A m)} {G : Book (Word A m) U}

def wordCap (κ : ℝ) (m N : ℕ) (L : ℝ) :=
  L * (Meet.Taylor.loss κ (box (combine N m)) + (box N).card)

theorem wordCap_nonneg {L : ℝ} (hL : 0 ≤ L) (κ : ℝ) (m N : ℕ) : 0 ≤ wordCap κ m N L :=
  mul_nonneg hL (add_nonneg (Meet.Taylor.loss_nonneg ..) (Nat.cast_nonneg _))

theorem Track.block_bound (t : Track A r J b G) : ∃ L > (0:ℝ),
    ∀ {p : Letters A} {κ : ℝ}, 0 < κ → Lower p κ → ∀ (hp : ∀ V x, 0 < entries p V x)
    (N : ℕ) (x : Word (Word A m × U) N) (W S : Finset Site),
      |G (box N) (blockTable p hp m N) x W S| ≤ wordCap κ m N L := by
  obtain ⟨L,hL,ht⟩ := t.bound
  refine ⟨L,hL,?_⟩
  intro p κ hκ hl hp N x W S
  refine ht (Meet.Taylor.loss_nonneg κ (box (combine N m))) (p := blockTable p hp m N) ?_ x W S
  intro z
  obtain ⟨a,b⟩ := Meet.Taylor.floor_log hκ hl (box (combine N m)) ((group A N m).symm z)
  simp only [blockTable,Meet.Taylor.loss]
  rw [abs_of_nonpos b]
  exact (neg_le.mp a).trans (le_add_of_nonneg_left zero_le_two)

theorem Track.nearby (t : Track A r J b G) (hp : ∀ V x, 0 < entries p V x)
    (hq : ∀ V x, 0 < entries q V x) (hh : Homogeneous p)
    (hs : Screened μ r p hp d M) (hw : Window N s v (move v (box s)))
    (hk : 0 < k) (hM : 0 ≤ M) (hc : Close (blockTable p hp m N) (blockTable q hq m N) k D a)
    (hB : 0 ≤ B) (hb : ∀ x W S, |G (box N) (blockTable p hp m N) x W S| ≤ B) :
    Moment (tape (blockTable q hq m N) J) k (screenCost r.length k s B M d a)
      (fun x => changeAt G μ (blockTable p hp m N) v x -
        changeAt G μ (blockTable p hp m s) 0 (Balance.crop hw.2.2.2.2.1 x)) := by
  have h₀ : (0:Site) ∈ box s := by simp [box,Fintype.mem_piFinset]
  have he := t.change_crop (block_crop hp hh hw.2.2.2.2.1 m) μ h₀
  simp only [add_zero] at he
  have ht := t.receive (hs N) hw hk hM hc hB hb
  simp only [localChange,he] at ht
  exact ht

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
