module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Pairing.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Continue a restart at a fixed depth through a real interval of
logarithmic times. Its endpoints are precisely the two mesh restarts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed

open Critical Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}

def curve (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (d : Spacing) (U : Reader A) (K : Channel (width m) A) (k : ℕ) (s : ℝ) :
    Letters A :=
  K.push^[k] (U.sensor.draw ((law ν S (probeUnit ν S p)
    (Speed.spacing (s - Real.log (width m) * k))).map (fun ω => d.val • ω)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}

theorem curve_time (hS : IsRawField S) (p : RealTest) (d : Spacing)
    (U : Reader A) (K : Channel (width m) A) (L n : ℕ) {k : ℕ} (hk : k ≤ n) :
    curve ν S p d U K k (Speed.time (Real.log (width L)) (Real.log (width m)) n) =
      Chain.fresh K (initial ν S (scale ν S p d) U m L) k n := by
  have ht : Speed.time (Real.log (width L)) (Real.log (width m)) n - Real.log (width m) * k
      = Speed.time (Real.log (width L)) (Real.log (width m)) (n-k) := by
    simp only [Speed.time,Nat.cast_sub hk]
    ring
  rw [curve,ht,← law_scale hS p d]
  rfl

theorem increment_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hS : IsRawField S) (p : RealTest) (d : Spacing) (U : Reader A)
    (K : Channel (width m) A) (D : Detector A X) (L : ℕ)
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ → ℕ}
    (hm : 0 < m) (hk : ∀ᶠ n in l, k n ≤ n)
    (h : ∃ C ≥ (0:ℝ), ∀ᶠ n in l, ∀ x ∈ Set.Icc
      (Speed.time (Real.log (width L)) (Real.log (width m)) n)
      (Speed.time (Real.log (width L)) (Real.log (width m)) (n+1)),
      ∃ v, HasDerivAt (fun s => D.read (curve ν S p d U K (k n) s)) v x ∧ ‖v‖ ≤ C*w n) :
    (fun n => D.read (Chain.fresh K (initial ν S (scale ν S p d) U m L) (k n) (n+1)) -
      D.read (Chain.fresh K (initial ν S (scale ν S p d) U m L) (k n) n)) =O[l] w := by
  let ℓ := Real.log (width m)
  let T := Speed.time (Real.log (width L)) ℓ
  have hℓ : 0 < ℓ := by
    have hw' : 1 < width m := by unfold width; omega
    exact Real.log_pos (by exact_mod_cast hw')
  obtain ⟨C,hC,h⟩ := h
  apply IsBigO.of_bound (C*ℓ)
  filter_upwards [hk,h] with n hn hs
  let F : ℝ → X := fun s => D.read (curve ν S p d U K (k n) s)
  let I := Set.Icc (T n) (T (n+1))
  have hT : T (n+1) = T n + ℓ := Speed.time_succ _ _ _
  have h₁ : T n ≤ T (n+1) := by rw [hT]; exact le_add_of_nonneg_right hℓ.le
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt F (deriv F x) I x := by
    obtain ⟨v,hv,_⟩ := hs x hx
    change HasDerivAt F v x at hv
    rw [hv.deriv]
    exact hv.hasDerivWithinAt
  have hb (x : ℝ) (hx : x ∈ Set.Ico (T n) (T (n+1))) : ‖deriv F x‖ ≤ C*w n := by
    obtain ⟨v,hv,hv'⟩ := hs x (Set.Ico_subset_Icc_self hx)
    change HasDerivAt F v x at hv
    rwa [hv.deriv]
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb
    (T (n+1)) (Set.right_mem_Icc.mpr h₁)
  have hgap : T (n+1) - T n = ℓ := by rw [hT,add_sub_cancel_left]
  rw [hgap] at he
  rw [← curve_time hS p d U K L (n+1) (hn.trans (Nat.le_succ n)),
    ← curve_time hS p d U K L n hn]
  refine he.trans ?_
  rw [mul_right_comm,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hC hℓ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed
end
