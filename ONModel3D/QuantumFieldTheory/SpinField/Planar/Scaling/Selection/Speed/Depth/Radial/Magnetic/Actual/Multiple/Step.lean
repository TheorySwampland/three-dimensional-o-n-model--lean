module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A comparison on a small panel controls one prediction step
on a large panel, provided the test admits a local approximation. -/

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

open Actual.Drift (Change origin center zero_place)
open Reverse (predict predict_contract)

theorem exchange (hp : ∀ S x, 0 < entries P S x) (hh : Homogeneous P)
    (hk : 0 < k) (hC : 0 ≤ C) (hF : Update.Dual.Priced P k a C F)
    (hv : v ∈ box M) (h : 2*M ≤ N) {f g : Test A M}
    (ht : normAt P k (f-g) ≤ T) (hi : M ≤ N) (hw : τ v (box M) ⊆ box N) :
    |gap hi hw F f - gap hi hw F g| ≤ 2*(1+(M:ℝ))^a*C*(1+M)^a*T := by
  rw [← map_sub]
  have hc := gap_cost hp hh hk hC hF hv (show M+M ≤ N by omega)
  exact (gap_bound hc (f-g)).trans (mul_le_mul_of_nonneg_left ht (by positivity))

variable {G Y₀ : Reverse.Row A N} {d₀ : ℝ}

set_option maxHeartbeats 1000000 in
theorem step (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hq : ∀ i, Lower (q₀ i) κ) (h₀ : Homogeneous (q₀ i)) (h₁ : Homogeneous (q₀ (i+1)))
    (he : K.push (q₀ i) = q₀ (i+1)) (hk : 2 ≤ k)
    (hC : 0 ≤ C) (hF : Update.Dual.Priced (q₀ i) k a C F) (hG : Update.Dual.Priced (q₀ (i+1)) k a C G)
    (hn : n ≤ M) (hM : 2*M ≤ N) (hi : M ≤ N)
    (hv : v ∈ box M) (hw : width m • v ∈ box M)
    (h' : τ v (box M) ⊆ box N) (h : τ (width m • v) (box M) ⊆ box N)
    (hY : ∀ f, F f = Y₀ f + G (predict hc hκ hq N i f))
    (f : Test A M) (g : Test A n)
    (hsmall : normAt (q₀ i) k (f-lift hn g) ≤ E*T)
    (hlocal : |Y₀ (place ((Finset.map_subset_map.mpr (box_subset hn)).trans h) g) -
      Y₀ (lift (hn.trans hi) g)| ≤ d₀*T)
    (herr : ∀ w ∈ box M, ∀ (hw : τ (width m • w) (box n) ⊆ box N)
        (hu : τ w (box M) ⊆ box N),
        |G (predict hc hκ hq N i (place hw g)) - G (place hu (predict hc hκ hq M i (lift hn g)))|
          ≤ d₀*T) :
    |gap hi h F f - gap hi h' G (predict hc hκ hq M i f)| ≤
      (2*(2*(1+(M:ℝ))^a*C*(1+M)^a*E)+3*d₀)*T := by
  have hF' := exchange (positive (hq i) hκ) h₀ (by omega) hC hF hw hM hsmall hi h
  have hG' := exchange (T := E*T) (positive (hq (i+1)) hκ) h₁ (by omega) hC hG hv hM
    (f := predict hc hκ hq M i f) (g := predict hc hκ hq M i (lift hn g))
    (by rw [← map_sub]; exact (predict_contract hc hκ hq (by omega) he _).trans hsmall) hi h'
  have hA := herr v hv ((Finset.map_subset_map.mpr (box_subset hn)).trans h) h'
  have hB := herr 0 (origin _) (by rw [smul_zero]; exact center (hn.trans hi)) (center hi)
  simp only [smul_zero] at hB
  rw [zero_place (hn.trans hi),zero_place hi] at hB
  simp only [gap_apply,Translate.place_lift,Reverse.lift_lift,hY] at hF' hG' ⊢
  rw [abs_le] at hF' hG' hA hB hlocal ⊢
  constructor <;> linarith only [hF'.1,hF'.2,hG'.1,hG'.2,hA.1,hA.2,hB.1,hB.2,hlocal.1,hlocal.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
