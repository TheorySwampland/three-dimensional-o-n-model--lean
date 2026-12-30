module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Enlargement

/-! Physical probes and the upper comparison for two strictly
enlarged windows use the same moving temperature and refinement. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Set Real Filter
open Equator.Loop.Time
open Equator.Loop.Time.Lower (test_shift window_shift closure_gap_shift)
open Equator.Loop.Time.Lower.Contact (test)
open Equator.Contact.Outer (Test)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open PulseWord.Algebra
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {b : ℕ → Length.Band} {t : ℕ → ℝ} {V : Filter Light.Index}

def Pairs (b : ℕ → Length.Band) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A B : Set ℂ}, IsOpen A → Sweep.Window A → IsOpen B → Sweep.Window B →
    Disjoint (closure A) (closure B) →
      Light.Strong V (Patch.joint b (test t ω A) (test t ω B)) Ω (M A) (M B)

def Enlargement (b : ℕ → Length.Band) (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A B X Y : Set ℂ}, Sweep.Window A → Sweep.Window B →
      IsOpen X → Sweep.Window X → IsOpen Y → Sweep.Window Y →
      closure A ⊆ X → closure B ⊆ Y → Disjoint (closure X) (closure Y) →
      Test V (Patch.joint b (test t ω A) (test t ω B)) (resolvent Ω (M X) (M Y))

theorem Pairs.shift (h : Pairs b Ω (planeNet N) t V) (s : ℝ) :
    Pairs b Ω (planeNet (Lower.Scale.units N s)) (fun i => t i + s) V := by
  intro ω hω A B ha ha' hb hb' hd
  rw [test_shift,test_shift,Lower.Scale.plane_smul,Lower.Scale.plane_smul]
  exact h ω hω (ha.smul₀ (exp_pos s).ne') (window_shift s ha')
    (hb.smul₀ (exp_pos s).ne') (window_shift s hb') (closure_gap_shift s hd)

theorem Enlargement.shift (h : Enlargement b Ω (planeNet N) t V) (s : ℝ) :
    Enlargement b Ω (planeNet (Lower.Scale.units N s)) (fun i => t i + s) V := by
  intro ω hω A B X Y ha hb hx hx' hy hy' hi hj hd
  rw [test_shift,test_shift,Lower.Scale.plane_smul,Lower.Scale.plane_smul]
  have hs := (exp_pos s).ne'
  refine h ω hω (window_shift s ha) (window_shift s hb)
    (hx.smul₀ hs) (window_shift s hx') (hy.smul₀ hs) (window_shift s hy') ?_ ?_
    (closure_gap_shift s hd)
  · rw [closure_smul₀' hs]
    exact image_mono hi
  · rw [closure_smul₀' hs]
    exact image_mono hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
