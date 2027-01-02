module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Product

/-! Pass from constant tests to arbitrary formal tests before making any estimate of their moments. -/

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

def trial (t : ℝ) (f : Word A s → Direction) :=
  Advance.weighted (Update.average p₁ s) (fun j => (mix a b t j).2)
    (projection hc p₀ (mix a b t) (le_refl s) f)

theorem trial_rate (f : Word A s → Direction) :
    Rate (fun t => trial hc hκ hu Y F V T i t f) (X *
      (signed (fun j => T j (i+1)) (projection hc p₀ a (le_refl s) f) +
        Advance.weighted (Update.average p₁ s) (fun j => F j (i+1)) (change hc p₀ a b (le_refl s) f))) := by
  have h := weighted_rate (Update.average p₁ s) (fun j => F j (i+1)) (fun j => T j (i+1))
    (g := fun t => projection hc p₀ (mix a b t) (le_refl s) f)
    (change_rate hc p₀ a b (le_refl s) f)
  rw [mix_zero] at h
  exact h

set_option maxHeartbeats 1100000 in
theorem series (ht : K.push (u i) = u (i+1)) (k : ℕ)
    (he : ∀ n ≤ k, Interior.defect hc hκ hu (T n) (layers hκ hu V n) i =
      (Potential.source hc hκ hu Y F V T n i).2) (g : Word A s → Direction) :
    coeff k (signed (fun j => T j i) g) = coeff k
      (signed (fun j => T j (i+1)) (projection hc p₀ a (le_refl s) g) +
        Advance.weighted (Update.average p₁ s) (fun j => F j (i+1)) (change hc p₀ a b (le_refl s) g)) := by
  have h := trial_rate hc hκ hu Y F V T i g (k+1)
  rw [coeff_succ_X_mul] at h
  symm
  apply h.unique
  rw [signed_terms]
  let P := trial hc hκ hu Y F V T i
  let f (j : ℕ) (z : Word A s) := C (coeff j (g z))
  have hm (t : ℝ) : coeff (k+1) (trial hc hκ hu Y F V T i t g) =
      (∑ j ∈ range (k+1), coeff (k+1-j) (P t (f j))) + coeff 0 (P t (f (k+1))) := by
    rw [trial,Advance.projected_terms,sum_range_succ,Nat.sub_self]
    rfl
  have hs : HasDerivAt (fun t => ∑ j ∈ range (k+1), coeff (k+1-j) (P t (f j)))
      (∑ j ∈ range (k+1), T (k-j) i (fun z => coeff j (g z))) 0 := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
    exact equation hc hκ hu Y F V T i ht (fun z => coeff j (g z)) (k-j) (he _ (Nat.sub_le ..))
  have h₀ := trial_rate hc hκ hu Y F V T i (f (k+1)) 0
  rw [coeff_zero_X_mul] at h₀
  simp_rw [hm]
  simpa only [add_zero] using! hs.add h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
