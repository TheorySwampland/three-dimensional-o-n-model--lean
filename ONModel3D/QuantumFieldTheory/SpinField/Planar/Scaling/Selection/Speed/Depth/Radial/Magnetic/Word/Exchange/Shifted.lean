module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Precision

/-! The same superexponential translation estimate holds at all depths on the retained slice, including its final layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real WordJet PowerSeries Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (move)
open Actual.Lattice (Close Compatible)
open TreeJet (late)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {l L : Filter ℕ} {N T j : ℕ → ℕ}
    {U : ℤ → Reference.Expansion ℕ A X}

open Actual.Lattice (read w)
open Meet (window)
variable {S : Finset Site} {i : ℤ} {s k B d : ℕ} {x : X} {v : Site} {M : ℝ}

theorem shifted (hn : Trace.Narrow l N T) (hc : ∀ i, Compatible (U i))
    (hu : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Track.Long L j T →
      ∀ k, Close L (Probe.scale j) T U k) :
    Shifted l N U := by
  intro k B M
  let P (s d : ℕ) : Prop := ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box ⌈exp (B*(d:ℝ))⌉₊,
    ∀ v : Site, ‖v‖ ≤ exp (B*(d:ℝ)) → ∀ f : (↥S → A) → ℝ, (∀ z, |f z| ≤ 1) →
      testNorm k 1 (Profile.test U s (-(d:ℤ)) f x -
        Profile.test U s (-(d:ℤ))
          (fun y : ↥(StatisticalMechanics.move v S) → A =>
            f (crop (z := v) (W := S) Subset.rfl y)) x) ≤ exp (-M*d)
  refine (TreeJet.later_iff (f := P)).mpr (Trace.uniform (P := P) ?_)
  intro L hl j hj ht
  have hw := hn.long hl hj ht
  have h₀ := (eventually_all_finset (range (k+1))).mpr
    (fun d _ => hu L hl j hj hw d (B+1) (⌈M⌉₊+1) (Nat.succ_pos _))
  filter_upwards [hw 1,hj.eventually_ge_atTop k,h₀] with s hs hk hh x hx S hS v hv f hf
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine le_trans (sum_le_sum ?_) (price _ _ hk M)
  intro d hd
  have he := hh d hd (-(j s:ℤ)) (Track.window_bound (Nat.succ_pos B) (by omega))
    (by omega) (by omega) x hx
  rw [Probe.window_eq] at he
  exact translated (hc _) hS (fun F hF => he _ (Probe.fits B (j s)) F hF v
    (hv.trans (fit B (j s)))) f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
