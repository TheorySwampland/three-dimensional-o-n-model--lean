module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two panel sizes enter independently. The long string
of predictions uses only one spatial tail estimate at any
given time, with no loss that compounds along the string. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Asymptotics Reference MeasureTheory NonGaussian
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (Step Physical)
open Offset (Frame Near gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Meet.Reading (positive)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m B n t k d a j : ℕ} {K : Channel (width m) A} {q : ℕ → ℕ → Letters A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K} {κ η ε δ : ℝ}
    {l : Filter ℕ} {R S L : ℕ → ℕ} {hq : ∀ s i, Lower (q s i) κ} {hκ : 0 < κ}

open Integrability (Strong Fine Rows)
open Meet.Green (discount discount_pos)
open Update.Dual (Priced reading)
open Update.Ring (input)
open Chain.Scale.Report.Gain.Carrier (Decays)

variable [NormedAddCommGroup X] {V W : Rows A X S} {p : ℕ → ℕ → Letters A}
    {u J D b h : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Translate (Margin place)
open Update (Layers posterior)
open Update.Ring (span)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono Cost)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside add_inside)
open Recovery.Layer.Band.Tree (combine le_combine)
open Critical.Cut (box_subset)
local notation "τ" => StatisticalMechanics.move

variable {r M N o : ℕ} {P Q : Letters A} {F : Reverse.Row A N}
    {H : Layers A} {T E z : ℝ} {v : Site}

variable {q₀ : ℕ → Letters A} {Y : ℕ → Reverse.Row A N} {C : ℝ} {i : ℕ}

open Reverse (band band_apply lift_lift lift_self normAt_lift normAt_sub predict_contract along)
open Finset
variable [Nonempty A] {e : ℝ} {L₀ t₀ : ℕ}

open Actual.Drift (Change)
variable {F₀ W₀ : ℕ → Reverse.Row A N} {c ω P₀ : ℝ}
local notation "b₀" => width m
local notation "J₀" => wide (width m) B D
local notation "M₀" => limit (B+1) o
local notation "P₁" => limit (wide (width m) B D) o


def need (k j : ℕ) := max (max (2*k) j) (input 0 k)

set_option maxHeartbeats 1800000 in
omit [Nonempty A] in
theorem link (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ i, Lower (q₀ i) κ)
    (hh : ∀ i, Homogeneous (q₀ i))
    (z : Chart b₀ B D o N) (hv : v ∈ box B) (ht : t ≤ D*o)
    (hM : M₀ ≤ P₁) (hn' : n ≤ M₀)
    (f : Test A n) (i : ℕ) (Y W : ℕ → Reverse.Row A N)
    (hk : 2 ≤ k) (hj : 2 ≤ j)
    (hf : normAt (q₀ i) (need k j) f ≤ T)
    (hr : ∀ u ≤ t₀, Update.Dual.Priced (q₀ (i+u)) k a (gain 1 o) (Y (i+u)))
    (hs : ∀ u < t₀, K.push (q₀ (i+u)) = q₀ (i+u+1))
    (hY : ∀ u < t₀, ∀ g, Y (i+u) g =
      W (i+u) g + Y (i+u+1) (Reverse.predict hc hκ hq N (i+u) g))
    (hW : ∀ u < t₀, Change (q₀ (i+u)) (b₀^(t-u)) j M₀ (B+1) (gain (δ-3) o) (W (i+u)))
    (hE : ∀ u < t₀, normAt (q₀ (i+u)) k
        (Chain.Scale.Report.Gain.Spatial.clipped hc hκ (fun j => hq (i+j)) (hn'.trans hM) f u -
         lift hM (Chain.Scale.Report.Gain.Spatial.clipped hc hκ (fun j => hq (i+j)) hn' f u)) ≤ E*T)
    (herr : ∀ u < t₀, ∀ g : Test A M₀, normAt (q₀ (i+u)) (input 0 k) g ≤ T →
      ∀ w ∈ box P₁, ∀ (hw : τ (width m • w) (box M₀) ⊆ box N) (hu : τ w (box P₁) ⊆ box N),
        |Y (i+u+1) (Reverse.predict hc hκ hq N (i+u) (place hw g)) -
          Y (i+u+1) (place hu (Reverse.predict hc hκ hq P₁ (i+u) (lift hM g)))|
          ≤ gain (δ-3) o*T)
    (hfee : 2*(rate a J₀ o*(1+(P₁:ℝ))^a*E)+3*gain (δ-3) o ≤ gain (δ-2) o)
    (ht' : t₀ ≤ t) :
    let d := Multiple.path hc hκ hq z hv ht (hn'.trans hM) f i Y
    ∀ u < t₀, |d u - d (u+1)| ≤ gain (δ-2) o*T := by
  intro d u hu
  let g := Chain.Scale.Report.Gain.Spatial.clipped hc hκ (fun j => hq (i+j)) hn' f u
  have hm (p : ℕ) (hp : 1 ≤ p) (hle : p ≤ need k j) :
      normAt (q₀ (i+u)) p g ≤ T :=
    (Reverse.clipped_contract hc hκ (fun j => hq (i+j)) hp
      (fun v hv => hs v (hv.trans hu)) hn' f).trans ((normAt_mono _ hle f).trans hf)
  have hp := (hW u hu) _ le_rfl v (box_subset (Nat.le_succ B) hv)
    ((Finset.map_subset_map.mpr (box_subset hM)).trans
      (z.place ((Nat.sub_le t u).trans ht) hv)) (Drift.center (hM.trans z.fit)) g
    (hm j (by omega) ((le_max_right ..).trans (le_max_left ..)))
  rw [Drift.zero_place] at hp
  obtain ⟨h',h₀,h₁,h₂⟩ := following_step hc hκ hq z hv ht (hn'.trans hM) f i Y (hu.trans_le ht')
  unfold d
  rw [h₁,h₂]
  have he := step (d₀ := gain (δ-3) o) hc hκ hq (hh _) (hh _) (hs _ hu) hk (Offset.gain_pos ..).le
    (hr u hu.le) (hr (u+1) hu) hM z.cover z.fit
    (z.shift _ ((Nat.sub_le t (u+1)).trans ht) _ hv) h₀ (z.place ((Nat.sub_le t (u+1)).trans ht) hv) h'
    (hY _ hu) _ g (hE u hu)
  refine le_trans (he ?_ (herr u hu _ (hm _ (Update.Ring.input_pos _ (by omega)) (le_max_right ..))))
    (mul_le_mul_of_nonneg_right hfee ((normAt_nonneg ..).trans hf))
  have hv' : b₀ • (b₀^(t-(u+1)) • v) = b₀^(t-u) • v := by
    rw [← mul_smul,← pow_succ',show t-(u+1)+1=t-u by omega]
  have heq {w : Site} (hw : w = b₀^(t-u) • v) (h : τ w (box M₀) ⊆ box N) :
      |W (i+u) (place h g) - W (i+u) (lift (hM.trans z.fit) g)| ≤ gain (δ-3) o*T := by
    subst w
    exact hp
  exact heq hv' _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
