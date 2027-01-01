module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A unit step of the prediction contracts the test. The price
of reducing to the parent consists of the error on a bounded
displacement and the defect of the nonlinear part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}


theorem triangle {w z z₀ u v x y a b C : ℝ}
    (h : |u-v| ≤ C) (g : |z-z₀| ≤ C) (he : |x-a| ≤ C) (hf : |y-b| ≤ C)
    (hw : w = u+x) (hz : z = v+y) :
    |w-z₀| ≤ 4*C + |a-b| := by
  rw [abs_le] at h g he hf
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2,g.1,g.2,he.1,he.2,hf.1,hf.2,hw,hz,
    le_abs_self (a-b),neg_le_abs (a-b)]

variable [Nonempty A]

set_option maxHeartbeats 2000000 in
theorem transport (hw : Frame l L R S q hκ hc hν η)
    (g : Small m l L R q c V)
    (h : Stable (width m) l L R q c W)
    (hr : Rough l L R (following q) (fun s i => V s (i+1)))
    (he : ∀ B : ℕ, ∀ᶠ s in l, ∀ i, Near B (L s) (R s) i → ∀ f, V s i f =
      W s i f + V s (i+1) (Reverse.predict hc hκ (hw.lower s) (S s) i f)) :
    Stable 1 l L R q c V := by
  obtain ⟨k,a,hk,hr⟩ := hr
  obtain ⟨j,hj,h⟩ := h
  obtain ⟨u,_,g⟩ := g
  let K₀ := max (max u j) (input 0 k)
  have hk' : 2 ≤ K₀ := hj.trans ((le_max_right u j).trans (le_max_left _ (input 0 k)))
  refine ⟨K₀,hk',fun B δ hδ => ?_⟩
  obtain ⟨ε,hε,hε'⟩ := exists_between hδ
  let J := max (wider B) (2*B)
  have hB : B ≤ J := by unfold J wider; omega
  have hJ : wider B ≤ J := le_max_left ..
  have hi : 2*B ≤ J := le_max_right ..
  filter_upwards [g J ε hε,h J ε hε,hr (2*B),he (2*B),hw.top.eventually (price B hε'),
    hw.top.eventually_ge_atTop (m+34),hw.top.eventually_ge_atTop B,hw.capacity 0 B,
    hw.transfer k a K₀ B 0 0 hk (le_max_right ..) ε] with s gs hs hR he hp hm hb hS ht
  have hG (i : ℕ) (h₀ : Near (2*B) (L s) (R s) i) :
      Change (q s i) 1 K₀ (room (wider B) (L s)) m (gain ε (L s)) (V s i) :=
    (gs i (h₀.mono hi)).mono ((le_max_left u j).trans (le_max_left ..))
      (room_mono hJ _) le_rfl le_rfl
  have hstart (i : ℕ) (h₀ : Near (2*B) (L s) (R s) i) :=
    (hG i h₀).mono le_rfl le_rfl hw.interior
      (le_mul_of_one_le_left (Offset.gain_pos ..).le (by norm_num : (1:ℝ) ≤ 4))
  suffices H : Hop (q s) (V s) m K₀ B (L s) (R s) (4*gain ε (L s)) from
    fun i h₀ => (walk hstart H hm hb h₀).mono le_rfl le_rfl le_rfl hp
  intro i h₀ n hn a ha v hv h' hz f T hf
  obtain ⟨p,r,hp',hr,rfl⟩ := parent hw.interior hv
  have hv' := box_subset (Nat.pow_le_pow_right (by decide : 0 < 2) ha) hp'
  have htest := input_unit (by omega) hf 0 0
  obtain ⟨g,hg,hg'⟩ := ht i h₀ _ (hR i h₀) n hn r hr f (below ..) htest
  obtain ⟨hu,hg₁⟩ := hg' p hv'
  obtain ⟨hu',hg₂⟩ := hg' 0 (origin _)
  refine ⟨p,hp',hu,hu',g,hg.high,?_⟩
  have h₁ : m+n ≤ n+depth m (L s) := by unfold Offset.depth; omega
  have h₂ : n+depth m (L s) ≤ S s := by
    have hh := (Translate.geometry m 0 (spread B (L s)) (le_refl (room (wider B) (L s)))).1
    have hv : room (wider B) (L s) ≤ extent m 0 B (L s) := hh
    omega
  have h₃ := move_inside hr (h₁.trans h₂)
  have h₄ := hg₁ h' hu
  have h₅ := hg₂ (by simpa only [smul_zero,zero_add] using h₃) hu'
  simp only [smul_zero,zero_add,one_pow,one_mul] at h₄ h₅
  have hu₁ := (map_subset_map.mpr (box_subset h₁)).trans (covers hS hv' hn).2
  have ht' := (hG i h₀).one ((Nat.le_add_right n (depth m (L s))).trans hn) hr h₃ hz hf
  have hx := (hs i (h₀.mono hi)).mono ((le_max_right u j).trans (le_max_left _ (input 0 k)))
    (room_mono hJ _) (spread_mono hB _) le_rfl
  have hw' : |W s i (place h' f)-W s i (place h₃ f)| ≤ gain ε (L s)*T := by
    have hy := hx _ (h₁.trans hn) p hv' hu₁ (center (h₁.trans h₂))
      (place (move_inside hr (le_refl (m+n))) f)
      (by rw [Translate.norm_place (positive (hw.lower s i) hκ) (hw.homogeneous s i)
        (by omega : 0 < K₀)]; exact hf : normAt (q s i) K₀ _ ≤ T)
    rw [zero_place (h₁.trans h₂),Translate.lift_place] at hy
    rw [translated m h' hr hu₁]
    exact hy
  rw [mul_assoc]
  exact triangle hw' ht' h₄ h₅ (he i h₀ _) (he i h₀ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
