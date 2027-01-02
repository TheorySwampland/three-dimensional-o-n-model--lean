module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Mount.Representative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Transfer the actual marked defect through the common likelihood cutoff. Use the ordinary representative to align both uncentered columns before recovering the centered evolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}
    {N : ℕ} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s} {μ : Schedule}
    {r : Route A (Word A m)}

def Near (l : Filter ℕ) (y : ℕ → ℝ) (p q : Time → Letters A) :=
  ∀ k : ℕ, 2 ≤ k → ∀ B > (0:ℝ), ∃ a : ℕ, ∀ᶠ s in slice l y B,
    Chain.Scale.Report.distance k a (p s) (q s) ≤ y s.1

def Aligned (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (l : Filter ℕ)
    (y : ℕ → ℝ) (hp : ∀ s, Lower (p s) κ) (hq : ∀ s, Lower (q s) κ)
    (n j : ℕ) (P H U : Time → Layers A) : Prop :=
  ∀ k ≥ (2:ℕ), ∀ B > (0:ℝ), ∀ᶠ s in slice l y B,
    NormLE (q (after s)) (2*k) (y s.1^j)
      (summed (q (after s)) (sharpen (p (after s)) (q (after s)) (Actual.Whitney.column hc hp hκ (n+1) P U s)) -
        summed (q (after s)) (Actual.Whitney.column hc hq hκ (n+1) H (moved p q U) s))

variable (h' : Setting ν δ hc β l y p S) (he : Screen ν δ)
    (hP : Local l y p 6 P) (hU : Local l y p 6 U)

include h' he hP hU

set_option maxHeartbeats 1600000 in
theorem pass (hq : ∀ s, Lower (q s) κ) (hne : Near l y p q)
    (hx : Small hc hκ l y hp n (j+1) P U) (hk : 2 ≤ k) (hB : 0 < B) :
    ∀ᶠ s in slice l y B, ∃ a : ℝ, NormLE (q (after s)) (2*k) (y s.1^j)
      (summed (q (after s)) (sharpen (p (after s)) (q (after s)) (raw hc hκ hp (n+1) P U s)) -
        a • (Hilbert.tests (q (after s))).one) := by
  obtain ⟨d,hd,C,hC,hf⟩ := raw_price (hq := hp) (hκ := hκ) h' he hP hU
    (by omega : 2 ≤ 2*(2*k)) hB (n+1)
  let ha (s : Time) (a : ℝ) := NormLE (p (after s)) (2*k) (y s.1^(j+1))
    (summed (p (after s)) (raw hc hκ hp (n+1) P U s) - a • (Hilbert.tests (p (after s))).one)
  let c (s : Time) := Classical.epsilon (ha s)
  have hb : ∀ᶠ s in slice l y B, ha s (c s) :=
    (hx k hk B hB).mono fun s hs => Classical.epsilon_spec (p := ha s) hs
  have hn (i : ℕ) (hi : 2 ≤ i) :
      ∃ a : ℕ, ∀ᶠ s in slice l y B,
        Chain.Scale.Report.distance i a (p (after s)) (q (after s)) ≤ y s.1 := by
    obtain ⟨a,h⟩ := hne i hi (B+1) (by positivity)
    exact ⟨a,(next_slice h'.positive B).eventually h⟩
  have ht := Change.transfer (p := p ∘ after) (q := q ∘ after) (F := raw hc hκ hp (n+1) P U)
    (c := c) (m := j+1) (scale_slice h'.positive B)
    (fun s => positive (hp (after s)) hκ) (fun s => positive (hq (after s)) hκ)
    hn (by omega : 2 ≤ 2*k) (by omega) hd hC (hf.mono fun _ hs => hs.1) hb
  exact ht.mono fun s h => ⟨c s,h⟩

theorem sharpen_raw (hq : ∀ s, Lower (q s) κ) (hκ : 0 < κ) (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B,
      summed (q (after s)) (sharpen (p (after s)) (q (after s)) (raw hc hκ hp n P U s)) =
        summed (q (after s)) (moved p q U (after s)) -
        summed (q (after s)) (sharpen (p (after s)) (q (after s)) (Actual.Whitney.column hc hp hκ n P U s)) := by
  obtain ⟨a,ha,C,hC,h₁⟩ := column_price (hq := hp) (hκ := hκ) h' he hP hU le_rfl hB n
  obtain ⟨b,hb,h₂⟩ := room hU h'.positive le_rfl (by positivity : 0 < B+1)
  filter_upwards [h₁,(next_slice h'.positive B).eventually h₂] with s h₁ h₂
  have hu := sharpen_decays (positive (hp (after s)) hκ)
    (positive (hq (after s)) hκ) (by decide : 0 < 2) h₁
  have hv := sharpen_decays (positive (hp (after s)) hκ)
    (positive (hq (after s)) hκ) (by decide : 0 < 2) h₂
  rw [raw,Change.sharpen_sub]
  exact Overlap.summed_difference (lt_min ha hb)
    (hv.mono le_rfl (min_le_right ..) (le_add_of_nonneg_right (mul_nonneg zero_le_two hC.le)))
    (hu.mono le_rfl (min_le_left ..) (le_add_of_nonneg_left (by positivity)))

end

section

variable (h : Setting ν δ hc β l y q S) (h' : Setting ν δ hc β l y p S)
    (he : Screen ν δ) (hH : Local l y q 6 H)
    (hP : Local l y p 6 P) (hU : Local l y p 7 U)

include h h' he hH hP hU

theorem move_small (hne : Near l y p q) (hx : Small hc hκ l y hp n (j+2) P U)
    (ha : Aligned hc hκ l y hp hq n (j+1) P H U) :
    Small hc hκ l y hq n j H (moved p q U) := by
  intro k hk B hB
  have hu := moved_local hκ hp hq h'.positive hU
  have hv := hU.lower h'.positive (by decide : 6 ≤ 7)
  obtain ⟨_,_,_,_,hr⟩ := raw_price (hq := hq) (hκ := hκ) h he hH hu le_rfl hB (n+1)
  filter_upwards [hr,pass h' he hP hv hq hne hx hk hB,
    sharpen_raw (hp := hp) h' he hP hv hq hκ hB (n+1),ha k hk B hB,
    absorb_nat (scale_slice h.positive B) (Nat.lt_succ_self j) 2]
    with s hr ht hs ha he
  obtain ⟨a,ht⟩ := ht
  refine ⟨a,?_⟩
  rw [two_mul] at he
  rw [hs] at ht
  rw [hr.2]
  convert (ht.add ha (by omega)).mono he using 1
  abel

theorem evolves (hne : Near l y p q) (hn : Normal β hκ l y hp U)
    (hh : ∀ s, Homogeneous (q s)) (hx : Evolves hc hκ l y hp hhp n (j+6) P U)
    (ha : Aligned hc hκ l y hp hq n (j+4) P H U) :
    Evolves hc hκ l y hq hh n j H (fixed hκ hq (moved p q U)) := by
  have hu := moved_local hκ hp hq h'.positive hU
  have hv := hU.lower h'.positive (by decide : 6 ≤ 7)
  refine restore h he hH hu (fixed_local hp h'.positive hU) (fixed_normal h h' hU hn) hh ?_
  exact move_small h h' he hH hP hU hne (small h' he hP hv hx) ha

end

section

open Chain.Scale.Report.Gain.Carrier.Balance (layers_tail)

omit [Nonempty A] in
theorem summed_error {z : Letters A} {U V : Layers A} {C D e : ℝ}
    (hk : 2 ≤ k) (he : 0 < e) (hD : 0 ≤ D)
    (hU : Decays z k e C U) (hV : Decays z k e D (V-U)) :
    NormLE z k D (summed z V - summed z U) := by
  have hv := Residual.sum_layers (by omega) hV hU
  rw [sub_add_cancel] at hv
  rw [← Overlap.summed_difference he (hv.mono hk le_rfl le_rfl)
    (hU.mono hk le_rfl (le_add_of_nonneg_left hD))]
  simpa only [range_zero,sum_empty,sub_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,
    mul_one] using layers_tail hk he hV 0

theorem perturb (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hU : Local l y q 6 U)
    (hk : 2 ≤ k) (hB : 0 < B) {e : ℝ} (he' : 0 < e)
    (ht : ∀ᶠ s in slice l y B, Decays (q s) (order k n) e (y s.1^j) (T s)) :
    ∃ C > (0:ℝ), ∀ᶠ s in slice l y B, NormLE (q (after s)) k (C*y s.1^j)
      (summed (q (after s)) (Actual.Whitney.column hc hq hκ n (H+T) U s) -
        summed (q (after s)) (Actual.Whitney.column hc hq hκ n H U s)) := by
  obtain ⟨a,ha,h₁⟩ := room hH h.positive (order_two k n) hB
  obtain ⟨b,hb,h₂⟩ := room hU h.positive (order_two k n) hB
  let d := min e (min a b)
  have hd : 0 < d := lt_min he' (lt_min ha hb)
  have hd₁ : d ≤ a := (min_le_right ..).trans (min_le_left ..)
  have hd₂ : d ≤ b := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨c,hc',C,hC,h₃⟩ := price (A := A) he m n k (by omega) hd
  have hy := scale_slice h.positive B
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,h₁,h₂,h.step le_rfl B hB,hy.pos,hy.zero.eventually_le_const one_pos]
    with s ht h₁ h₂ hs hi hl
  have hw := h₃ hc (positive (hq s) hκ) (positive (hq (after s)) hκ) hs.1
    (h₁.mono le_rfl hd₁ le_rfl) (h₂.mono le_rfl hd₂ le_rfl)
  rw [mul_comm C]
  exact summed_error hk hc' (by positivity) hw.1 (hw.2 (pow_pos hi _)
    (pow_le_one₀ hi.le hl) (ht.mono le_rfl (min_le_left ..) le_rfl))

end

section

open Actual.Overlap (Trial)
open Actual.Stream (Data Match)
open Actual.Whitney (Marked layer)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Detector A X}
    {N : ℕ} {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s} {μ : Schedule}
    {r : Route A (Word A m)} {J t a : ℕ}
    {F G : ∀ s : Time, Reverse.Row A (S s.1)}
    {R R' : ∀ s : Time, Update.Power.Pair A (S s.1)}

variable (h : Data ν δ hc β r μ hκ l y hp hq hh V D hN hs)
    (f : Trial hc β hκ l y hq hh S H F R t)
    (g : Trial hc β hκ l y hp hhp S P G R' t)

local notation "G₀" => Actual.Whitney.Dual.moved hκ hq p S G

section

include h f g

theorem choose (hM : Match l y hh S (V+layer p q P) H G₀ F j a)
    (hj : 4 ≤ j) (hJ : 2 ≤ J) (hB : 0 < B) :
    ∃ W : Time → Layers A, ∃ d > (0:ℝ), ∃ b > (0:ℝ), ∃ u : ℕ,
      ∀ᶠ s in slice l y B, Decays (q s) (2*J) d (y s.1^j) (W s) ∧
        Decays (q s) (2*J) d (y s.1^3) (Actual.Whitney.raw p q P H W s) ∧
        Shifts (hh s) (2*J) b (y s.1^(-(u:ℝ)))
          (summed (q s) (V s) - summed (q s) (Actual.Whitney.raw p q P H W s)) := by
  obtain ⟨c,hc',b,hb,u,W,hw⟩ := Actual.Whitney.choose h f g hM hj J hJ hB
  obtain ⟨e,he,hu⟩ := Actual.Whitney.representative h g hJ hj hc' hB hw
  refine ⟨W,min c e,lt_min hc' he,b,hb,u,?_⟩
  filter_upwards [hw,hu] with s hw hu
  have ht := hu.combined
  rw [zero_add] at ht
  exact ⟨hw.field.mono le_rfl (min_le_left ..) le_rfl,
    hu.field.mono le_rfl (min_le_right ..) le_rfl,ht⟩

set_option maxHeartbeats 2000000 in
theorem chosen (hP : Local l y p 7 P) (hU : Local l y p 7 U)
    (hM : Match l y hh S (V+layer p q P) H G₀ F j a) (hj : 4 ≤ j)
    (hB : 0 < B) (hR : Marked hc hκ l y hp hq hh V B n k j) :
    ∃ W : Time → Layers A, ∃ d > (0:ℝ),
      (∀ᶠ s in slice l y B, Decays (q s) (order k n) d (y s.1^j) (W s)) ∧
      ∀ᶠ s in slice l y B, NormLE (q (after s)) k (y s.1^j)
        (summed (q (after s)) (sharpen (p (after s)) (q (after s)) (Actual.Whitney.column hc hp hκ n P U s)) -
          summed (q (after s)) (Actual.Whitney.column hc hq hκ n (H+W) (moved p q U) s)) := by
  obtain ⟨J,hJ,hR⟩ := hR
  let M := max J (order k n)
  have ht : J ≤ M := le_max_left ..
  have hi : order k n ≤ 2*M := (le_max_right J _).trans (by change M ≤ 2*M; omega)
  obtain ⟨W,d,hd,b,hb,u,hw⟩ := choose h f g hM hj (hJ.trans ht) hB
  obtain ⟨c,hc',h₁⟩ := (hP.lower h.positive (by decide : 5 ≤ 7)) (2*J) (by omega) B hB
  obtain ⟨e,he,h₂⟩ := (hU.lower h.positive (by decide : 5 ≤ 7)) (2*J) (by omega) B hB
  have h₃ := lt_min hd (lt_min hc' he)
  have hr := hR _ h₃ b hb u (Actual.Whitney.raw p q P H W) P U
    (hw.mono fun _ h => ⟨h.2.1.mono (by omega) (min_le_left ..) le_rfl,
      h.2.2.mono (by omega) le_rfl le_rfl⟩)
    ((h₁.and h₂).mono fun _ h => ⟨h.1.mono le_rfl
      ((min_le_right ..).trans (min_le_left ..)) le_rfl,h.2.mono le_rfl
      ((min_le_right ..).trans (min_le_right ..)) le_rfl⟩)
  refine ⟨W,d,hd,hw.mono fun _ h => h.1.mono hi le_rfl le_rfl,?_⟩
  rw [← Actual.Whitney.raw_sum p q P H W]
  exact hr

end

section

include h f g

theorem aligned (hq₀ : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hP : Local l y p 7 P) (hU : Local l y p 7 U)
    (hM : Match l y hh S (V+layer p q P) H G₀ F (j+1) a) (hj : 4 ≤ j+1)
    (hR : ∀ k ≥ (2:ℕ), ∀ B > (0:ℝ), Marked hc hκ l y hp hq hh V B (n+1) k (j+1)) :
    Aligned hc hκ l y hp hq n j P H U := by
  intro k hk B hB
  have ht : 2 ≤ 2*k := by omega
  obtain ⟨W,d,hd,hw,hx⟩ := chosen h f g hP hU hM hj hB (hR _ ht B hB)
  have hu := moved_local hκ hp hq h.positive hU
  obtain ⟨C,_,hh'⟩ := perturb (hκ := hκ) (hq := hq) hq₀ he hH hu ht hB hd hw
  filter_upwards [hx,hh',absorb_nat (scale_slice h.positive B)
    (Nat.lt_succ_self j) (1+C)] with s hx hh' hv
  rw [add_mul,one_mul] at hv
  exact (hx.chain hh' (by omega)).mono hv

theorem evolution (hq₀ : Setting ν δ hc β l y q S) (hp₀ : Setting ν δ hc β l y p S)
    (he : Screen ν δ) (hH : Local l y q 6 H) (hP : Local l y p 7 P) (hU : Local l y p 7 U)
    (hn : Normal β hκ l y hp U) (hx : Evolves hc hκ l y hp hhp n (j+6) P U)
    (hM : Match l y hh S (V+layer p q P) H G₀ F (j+5) a)
    (hR : ∀ k ≥ (2:ℕ), ∀ B > (0:ℝ), Marked hc hκ l y hp hq hh V B (n+1) k (j+5)) :
    Evolves hc hκ l y hq hh n j H (fixed hκ hq (moved p q U)) := by
  exact evolves hq₀ hp₀ he hH (hP.lower h.positive (by decide)) hU h.near hn hh hx
    (aligned (j := j+4) h f g hq₀ he hH hP hU hM (by omega) hR)

end

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
