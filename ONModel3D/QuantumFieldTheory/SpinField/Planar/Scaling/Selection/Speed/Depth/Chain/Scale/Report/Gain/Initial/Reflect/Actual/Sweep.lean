module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Actual.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single reserve covers every forward step from every translated test in the sampled window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Actual

open Filter MeasureTheory Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Network.Height (Hidden)
open Selection.Letter.Packet.Field.Radial (System)
open Real (log exp)
open scoped Topology Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ C D b W q d : ℝ} {m L a k : ℕ} {R : Spacing} {U : Set (FieldLaw 2)}

open Reference Carrier Readout
open Reflect.Window (Lane Features atTime scale Admits)
open Shape (Physics Request Stock)
open Reflect.Source (Meter)
open Recovery.Layer.Band
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet (PositiveScale)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A} {hk : Meet.Mixing.Interior K}
    {P : Physics} {l l₀ : Filter ℕ} {w : ℕ → ℝ}
    {y u σ G η κ ε : ℝ} {h B t r₀ : ℕ} {s : Request P B y u ε}
    {z : ℕ → Letters A} {F : ℕ → ∀ r, Word A r → ℝ}
    {T : ∀ i, Sensor A 0 (Chain.radius m L i)}

def anchor (t : ℕ) (x : Test w G) (j : ℤ) : ℕ :=
  Depth.move (x.1.2.val+j) (x.1.1+t)

theorem sweep (hw : PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop)
    {E : ℕ → Prop} (he : ∀ᶠ i in l₀, E i) (t h : ℕ) (hC : 0 < C) (G : ℝ) :
    ∀ᶠ x in sample l w h G, ∀ j : ℤ, (j.natAbs:ℝ) ≤ C*(1-log x.2) →
      ∀ k : ℕ, (k:ℝ) ≤ C*(1-log x.2) →
      E (anchor t x j + k) ∧ anchor t x (j+k) = anchor t x j + k := by
  let U := G + 2*C*(1+↑(2*h:ℕ)) + t
  have hv := hr.all hw (((eventually_gt_atTop 0).filter_mono ht).and he) U
  have hx : Tendsto (fun x : Test w G => x.1.1) (sample l w h G) l₀ :=
    (tendsto_comap.comp (first l w h G)).mono_right hl
  have hb : ∀ᶠ x in sample l w h G, w x.1.1 ^ (2*h) ≤ x.2 :=
    eventually_inf_principal.mpr (.of_forall fun _ h => h)
  filter_upwards [hx.eventually hv,hx.eventually hw.large,hx.eventually hw.pos,hb]
    with x hv hl hp hb j hj k hk
  have hs := Real.log_le_log (pow_pos hp _) hb
  rw [Real.log_pow] at hs
  have hw' : 1-log x.2 ≤ (1+↑(2*h:ℕ))*Meet.window w x.1.1 := by
    unfold Meet.window at hl ⊢
    linarith only [hs,hl,Nat.cast_nonneg (α := ℝ) (2*h)]
  have hstep (i : ℕ) (hi : i ≤ k) : 0 < anchor t x j + i ∧ E (anchor t x j + i) := by
    apply hv
    have hd : Nat.dist x.1.1 (anchor t x j+i) ≤ x.1.2.val.natAbs+j.natAbs+t+k := by
      have := Int.natAbs_add_le x.1.2.val j
      unfold Nat.dist anchor Depth.move
      omega
    refine (Nat.cast_le.mpr hd).trans ?_
    simp only [Nat.cast_add]
    unfold U
    linarith only [x.1.2.property,hj,hk,mul_le_mul_of_nonneg_left hw' hC.le,
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) t) hl]
  refine ⟨(hstep k le_rfl).2,?_⟩
  have h₀ := (hstep 0 (Nat.zero_le _)).1
  unfold anchor Depth.move at h₀ ⊢
  omega

theorem length (hm : 1 ≤ m) :
    ∃ C > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ d⁻¹ →
      ∃ k : ℕ, (k:ℝ) ≤ C*(1-log d) ∧ n ≤ width m^k := by
  have hu := Chain.log_width hm
  have h₁ := inv_pos.mpr hu
  refine ⟨(log (width m))⁻¹+1,by positivity,?_⟩
  intro d hd hd' n hn
  let k := ⌈-log d / log (width m)⌉₊
  refine ⟨k,?_,?_⟩
  · have hl := Real.log_nonpos hd.le hd'
    have h₂ := Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr hl) hu.le)
    rw [div_eq_mul_inv] at h₂
    unfold k
    rw [div_eq_mul_inv]
    linarith only [h₂,hl,h₁]
  have h₂ : d⁻¹ ≤ (width m:ℝ)^k := by
    rw [← Real.log_le_log_iff (inv_pos.mpr hd) (pow_pos (Nat.cast_pos.mpr (width_pos m)) k),
      Real.log_inv,Real.log_pow]
    exact (div_le_iff₀ hu).mp (Nat.le_ceil _)
  exact_mod_cast hn.trans h₂

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
