module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Adjoint

/-! Test a finite prediction against its own table and pass the energy bound to the full posterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter Finset MeasureTheory Reference Meet.Reading
open Recovery.Layer.Band
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {N r : ℕ} {f : Word A N → ℝ} {K : Site → Word A r → Law A}
    {G : Hilbert p} {B D : ℝ}

theorem average_bound (hp : ∀ S x, 0 < entries p S x)
    (hG : Tree.Predicts K q.toMeasure p.toMeasure f G)
    (ho : Tree.Output K q.toMeasure p.toMeasure) (hb : ∀ w, |f w| ≤ B) (hB : 0 ≤ B) :
    ∀ᶠ M in atTop, ∀ v : Word A M, |(Hilbert.sample p hp).average (box M) v G| ≤ B := by
  filter_upwards [hG, ho] with M hM hout v
  obtain ⟨h, hcol⟩ := hM
  let a := (Hilbert.sample p hp).average (box M) v G
  let W (w : Word A (Tree.combine M r)) :=
    entries q (box (Tree.combine M r)) w * (Tree.transition K w).mass v
  have he : entries p (box M) v * a = ∑ w, W w * f (Tree.extract h w) :=
    (Spatial.integral_average hp v G).symm.trans (hcol v)
  have hmass : entries p (box M) v = ∑ w, W w := hout v
  have hw (w : Word A (Tree.combine M r)) : 0 ≤ W w :=
    mul_nonneg measureReal_nonneg ((Tree.transition K w).positive v).le
  apply (mul_le_mul_iff_of_pos_left (hp (box M) v)).mp
  calc
    entries p (box M) v * |a| = |entries p (box M) v * a| := by
      rw [abs_mul, abs_of_pos (hp (box M) v)]
    _ ≤ ∑ w, W w * |B| := by
      rw [he]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_nonneg (hw w)]
      exact mul_le_mul_of_nonneg_left ((hb _).trans (le_abs_self B)) (hw w)
    _ = entries p (box M) v * B := by rw [abs_of_nonneg hB, ← sum_mul, ← hmass]

theorem energy (hp : ∀ S x, 0 < entries p S x)
    (hG : Tree.Predicts K q.toMeasure p.toMeasure f G)
    (ho : Tree.Output K q.toMeasure p.toMeasure) (hb : ∀ w, |f w| ≤ B) (hB : 0 ≤ B)
    (hbound : ∀ᶠ M in atTop, ∀ g : Word A M → ℝ, (∀ v, |g v| ≤ B) →
      |∑ v, (entries p (box M) v * (Hilbert.sample p hp).average (box M) v G) * g v| ≤ D) :
    ∀ᶠ M in atTop, ‖(Hilbert.sample p hp).localize (box M) G‖ ^ 2 ≤ D := by
  filter_upwards [average_bound hp hG ho hb hB, hbound] with M hM hbM
  let P := Hilbert.sample p hp
  let g (v : Word A M) := P.average (box M) v G
  have he := P.norm_expand (box M) g
  change ‖(Hilbert.tests p).expand (box M) g‖ ^ 2 = ∑ v, entries p (box M) v * g v ^ 2 at he
  calc
    ‖P.localize (box M) G‖ ^ 2 = ∑ v, (entries p (box M) v * g v) * g v := by
      rw [P.localize_apply, Sample.projection]
      simpa only [g, pow_two, mul_assoc] using he
    _ ≤ |∑ v, (entries p (box M) v * g v) * g v| := le_abs_self _
    _ ≤ D := hbM g hM

variable [Nonempty A]

theorem norm_sq {b : ℕ} {T : Channel b A} (hp : ∀ S x, 0 < entries p S x)
    (hk : T.push q = p) (hq : ∀ S x, 0 < entries q S x) (F : Hilbert q)
    (h : ∀ᶠ M in atTop,
      ‖(Hilbert.sample p hp).localize (box M) (Reverse.posterior (Hilbert.sample q hq) hk F)‖ ^ 2 ≤ D) :
    ‖Reverse.posterior (Hilbert.sample q hq) hk F‖ ^ 2 ≤ D := by
  let Q := Hilbert.sample q hq
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  apply le_of_tendsto (((Reverse.convergence Q hk F).comp hshift).norm.pow 2)
  filter_upwards [h] with M hM
  change ‖Reverse.stage Q T p (cubes.box (M + 1)) F‖ ^ 2 ≤ D
  rw [← Reverse.project Q hk]
  exact hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
