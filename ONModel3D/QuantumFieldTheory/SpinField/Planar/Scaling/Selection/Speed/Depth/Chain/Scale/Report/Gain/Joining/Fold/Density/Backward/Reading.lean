module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Equation

/-! On the same physical panel, the signed row splits into its propagated part and the conditional covariance of the extensive field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Finset Reference
open Actual
open Actual.Update.Power (Pair Form extract update update_form)
open Actual.Jet (curve point layers)
open Actual.Ancestor Advance Marginal.Field
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x)

open WordJet PowerSeries
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Potential.Posterior (projection projection_eq crop)
variable {κ : ℝ} {u : ℕ → Letters A} (hκ : 0 < κ)
    (hu : ∀ i, Lower (u i) κ) (Y : Jet.Field u) (F : Jet.Law A s)
    (V : Jet.Field u) (T : Jet.Law A s) (i : ℕ)

local notation "p₀" => positive (hu i) hκ
local notation "p₁" => positive (hu (i+1)) hκ
local notation "a" => point hκ hu Y F i
local notation "b" => point hκ hu V T i

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mix_zero (g v : ℕ → Pair A s) : mix g v 0 = g := by
  funext k
  rw [mix,zero_smul,add_zero]

def change (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (g v : ℕ → Pair A s) {n N : ℕ} (h : n ≤ N) (f : Word A n → Direction) :=
  covariance hc hp g N (total v (combine N m)) (crop (h.trans (le_combine N m)) f)

theorem change_rate (g v : ℕ → Pair A s) {n N : ℕ} (h : n ≤ N)
    (f : Word A n → Direction) (z : Word A N) :
    Rate (fun t => projection hc hp (mix g v t) h f z) (X * change hc hp g v h f z) := by
  simp_rw [← projection_eq]
  exact projected g v hc hp _ _

set_option maxHeartbeats 1000000 in
theorem reading (ht : K.push (u i) = u (i+1)) (f : Reverse.Test A s) (n : ℕ)
    (he : Interior.defect hc hκ hu (T n) (layers hκ hu V n) i =
      (Potential.source hc hκ hu Y F V T n i).2) :
    T n i f = coeff n
      (signed (fun j => T j (i+1)) (projection hc p₀ a (le_refl s) (fun z => C (f z))) +
        Advance.weighted (Update.average p₁ s) (fun j => F j (i+1))
          (change hc p₀ a b (le_refl s) (fun z => C (f z)))) := by
  have h := weighted_rate (Update.average p₁ s) (fun j => F j (i+1)) (fun j => T j (i+1))
    (g := fun t => projection hc p₀ (mix a b t) (le_refl s) (fun z => C (f z)))
    (change_rate hc p₀ a b (le_refl s) (fun z => C (f z))) (n+1)
  rw [coeff_succ_X_mul,mix_zero] at h
  exact (equation hc hκ hu Y F V T i ht f n he).unique h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
