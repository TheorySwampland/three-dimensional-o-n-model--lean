module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Unit

/-! Transport the entire signed covariance on the original finite support. The centered subtraction is part of the coordinate identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Finset PowerSeries WordJet Reference
open scoped Classical

variable {X A I : Type} [Fintype A] [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {R : FormalMultilinearSeries ℝ X X}
    {U V : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {S : Finset Site}

theorem Same.read (h : Same R U V s j) (hR : R 0 = 0)
    {g : X → (↥S → A) → Direction}
    (hg : ∀ a, Arm.Graded (fun z => g z a)) (x : X) :
    replace R (fun z => Lag.read V s j z (g z)) x =
      Lag.read U s j x (fun a => replace R (fun z => g z a) x) := by
  unfold Lag.read
  rw [replace_sum hR (fun a _ =>
    (Profile.ray_graded (V (-(j:ℤ)) S a s)).mul (hg a))]
  refine sum_congr rfl fun a _ => ?_
  rw [replace_mul hR (Profile.ray_graded _) (hg a),replace_ray hR,h S a]

theorem Same.read_constant (h : Same R U V s j) (hR : R 0 = 0)
    (f : (↥S → A) → ℝ) (x : X) :
    replace R (fun z => Lag.read V s j z (fun a => C (f a))) x =
      Lag.read U s j x (fun a => C (f a)) := by
  rw [h.read hR (g := fun _ a => C (f a)) (fun _ => Arm.Graded.constant _)]
  simp only [replace_constant hR]

theorem Same.pair (h : Same R U V s j) (hR : R 0 = 0)
    {g : X → (↥S → A) → Direction}
    (hg : ∀ a, Arm.Graded (fun z => g z a)) (f : (↥S → A) → ℝ) (x : X) :
    replace R (fun z => Actual.Ancestor.Insert.pair (Lag.read V s j z) f (g z)) x =
      Actual.Ancestor.Insert.pair (Lag.read U s j x) f (fun a => replace R (fun z => g z a) x) := by
  let a := fun z v => g z v * C (f v)
  have ha (v) : Arm.Graded (fun z => a z v) := (hg v).mul (Arm.Graded.constant _)
  have hb := read_graded V s j ha
  have hc := read_graded V s j (S := S) (g := fun _ _ => 1) (fun _ => Arm.Graded.one)
  have hd := read_graded V s j hg
  have he := read_graded V s j (g := fun _ v => C (f v)) (fun _ => Arm.Graded.constant _)
  have h₁ := h.read_constant hR (fun _ : ↥S → A => 1) x
  simp only [map_one] at h₁
  unfold Actual.Ancestor.Insert.pair
  rw [subtract hR (hb.mul hc) (hd.mul he),replace_mul hR hb hc,replace_mul hR hd he,
    h.read hR ha,h₁,h.read hR hg,h.read_constant hR]
  simp only [a,replace_mul hR (hg _) (Arm.Graded.constant _),replace_constant hR]

theorem Same.signed (h : Same R U V s j) (hR : R 0 = 0) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark) {g : X → (↥(box (j^2)) → A) → Direction}
    (hg : ∀ a, Arm.Graded (fun z => g z a)) (x : X) :
    replace R (fun z => Lag.signed m V s j w z (g z)) x =
      Lag.signed m U s j w x (fun a => replace R (fun z => g z a) x) := by
  let f := fun z a => g z (core j w a)
  have hf (a) : Arm.Graded (fun z => f z a) := hg _
  let p := fun z => Actual.Ancestor.Insert.pair (Lag.read V s j z) (product j w m) (f z)
  have hp : Arm.Graded p :=
    ((read_graded V s j (fun a => (hf a).mul (Arm.Graded.constant (product j w m a)))).mul
      (read_graded V s j (fun _ => Arm.Graded.one))).sub
    ((read_graded V s j hf).mul (read_graded V s j
      (fun a => Arm.Graded.constant (product j w m a))))
  change replace R (fun z => p z * Lag.normalize m V s j w z) x = _
  rw [replace_mul hR hp (normalize_graded _ _ _ _ _),h.normalize hR]
  unfold p
  rw [h.pair hR hf]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
