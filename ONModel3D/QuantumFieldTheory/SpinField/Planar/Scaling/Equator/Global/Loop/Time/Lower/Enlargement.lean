module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.SoftPair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Result

/-! Upper comparison with strictly enlarged windows on the chosen physical refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact (test)
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : Net H}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Filter Light.Index}

open PulseWord.Algebra
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

/-- The upper variational comparison allows both partners to have
a collar. The actual lattice probes need only be measurable. -/
def Enlargement (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (t : ℕ → ℝ)
    (V : Filter Light.Index) : Prop :=
  ∀ (ω : ℕ → Circle × ℂ), (∀ i, (ω i).2 ∈ cell) →
    ∀ {A B X Y : Set ℂ}, Sweep.Window A → Sweep.Window B →
      IsOpen X → Sweep.Window X → IsOpen Y → Sweep.Window Y →
      closure A ⊆ X → closure B ⊆ Y → Disjoint (closure X) (closure Y) →
      Test V ((test t ω A).joint (test t ω B)) (resolvent Ω (M X) (M Y))

theorem Enlargement.shift (h : Enlargement Ω (planeNet N) t V) (s : ℝ) :
    Enlargement Ω (planeNet (Scale.units N s)) (fun i => t i + s) V := by
  intro ω hω A B X Y ha hb hx hx' hy hy' hi hj hd
  rw [test_shift,test_shift,Scale.plane_smul,Scale.plane_smul]
  have hs := (exp_pos s).ne'
  refine h ω hω (window_shift s ha) (window_shift s hb)
    (hx.smul₀ hs) (window_shift s hx') (hy.smul₀ hs) (window_shift s hy') ?_ ?_
    (closure_gap_shift s hd)
  · rw [closure_smul₀' hs]
    exact image_mono hi
  · rw [closure_smul₀' hs]
    exact image_mono hj

theorem Enlargement.upper [V.NeBot] (h : Enlargement Ω M t V) (hP : Pairs Ω M t V)
    (hV : V ≤ Light.mesh U) (ht : Tendsto t U atTop) (hΩ : ‖Ω‖ = 1)
    {ω : ℕ → Circle × ℂ} (hω : ∀ i, (ω i).2 ∈ cell)
    {A B X Y : Set ℂ} (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : IsOpen X) (hx' : Sweep.Window X) (hy : IsOpen Y) (hy' : Sweep.Window Y)
    (hi : closure A ⊆ X) (hj : closure B ⊆ Y) (hd : Disjoint (closure X) (closure Y))
    {y : ℝ} (he : mutualInfo Ω (M X) (M Y) < y) :
    ∀ᶠ i in V, Light.Patch.cost (test t ω A) (test t ω B) i < y := by
  obtain ⟨p,C,hp,hC,hs⟩ := Contact.soft_pair ht hω ha hb
    (hd.mono (hi.trans subset_closure) (hj.trans subset_closure))
  exact eventually_lt hΩ (Light.Patch.positive _ _) (Light.Patch.normalized _ _)
    hp hC (hs.filter_mono hV) (h ω hω ha hb hx hx' hy hy' hi hj hd)
    (hP.finite hV ht hΩ hx hx' hy hy' hd) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
