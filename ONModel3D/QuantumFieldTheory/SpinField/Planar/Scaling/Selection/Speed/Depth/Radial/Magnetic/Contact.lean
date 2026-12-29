module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Contact

/-! Stationary contact when the full magnetic record is already read to arbitrary order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Asymptotics Filter Module Reference Meet Residue
open Meet.Detection Meet.Posterior Meet.Resolvent Meet.Trajectory
open Letter (Experiment)
open Selection.Path (origin)
open Selection.Path.Move (Agree values)
open scoped Topology

variable {X : Type} {V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ℕ} {a : ℕ → ℝ}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {y : ℕ → X} {z : ℕ → V}

private theorem full_estimate (hb : BoundedCoeff l raw) :
    Estimate l a raw z (fun _ _ => ContinuousLinearMap.id ℝ V) (fun _ _ => raw) := by
  have hrestrict (s i : ℕ) :
      restrict (fun _ => ContinuousLinearMap.id ℝ V) raw s i = raw s i := by
    ext x
    simp [restrict]
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro B
    apply IsBigO.of_norm_le
    intro s
    simpa only [norm_one] using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun B => IsBigO.of_norm_le fun s => ?_⟩
    simp [Real.exp_nonneg]
  · intro i
    refine ⟨1, zero_lt_one, Eventually.of_forall fun B => IsBigO.of_norm_le fun s => ?_⟩
    simp [hrestrict, Real.exp_nonneg]
  · intro B
    refine ⟨0, Eventually.of_forall fun D i ε hε => (hb i).trans (IsBigO.of_norm_le fun s => ?_)⟩
    simpa only [norm_one, Real.norm_of_nonneg (Real.exp_nonneg _), Real.one_le_exp_iff,
      zero_mul, zero_add] using mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (depth a D s))
  · intro B i
    refine ⟨1, zero_lt_one, Eventually.of_forall fun D => ⟨0, le_rfl,
      Eventually.of_forall fun s => ⟨depth a D s, le_rfl, fun _ => raw s i, rfl, ?_, ?_⟩⟩⟩
    · simp [hrestrict]
    · intro j hj
      simp

private theorem full_prediction (h : Agree l a (values raw (fun _ => y)) (fun _ => z)) :
    Prediction l y a z (fun _ _ => ContinuousLinearMap.id ℝ V) (fun _ _ => raw) := by
  intro B
  refine ⟨0, 1, zero_lt_one, Eventually.of_forall fun D => ⟨z, ?_, ?_⟩⟩
  · apply IsBigO.of_norm_le
    intro s
    simp [Real.exp_nonneg]
  · intro N
    simpa only [zero_mul, Real.exp_zero, one_mul, values] using h N

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ X] {H E J : Type*}
    [NormedAddCommGroup H] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]
    [Fintype A] [MeasurableSpace A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {c : ℕ} {C : Channel c A} {D : Detector A X} {h : X → H} {U : X → Reader A}
    {G : X → Source} {p : X → Table A} {Z : X → V} {q : ℕ → ℤ → Letters A}
    {w : ℕ → ℝ} {m : ℕ} {b : Basis ι ℝ X} {p₀ : Letter.Pattern A → MvPowerSeries ι ℝ}
    {B : Cylinders A J} {t : Base ℕ E J}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (E × J))}

/-- The same experiment supplies the two detector limits. The full magnetic
record supplies the stationary and next-visit comparisons directly. -/
theorem contact
    (P : Reference.Family C D h U G p) (e : Experiment C b D p₀ (P.letter 0))
    (hm : 2 ≤ m) (hw : PositiveScale l w)
    (hq : Tendsto (fun s => D.read (q s 0)) l (𝓝 (D.read (P.letter 0))))
    {τ : ℕ → e.σ} (ht : Tendsto τ l e.l)
    (h₀ : Layer.Fits l b D (B.words t r 0) (e.law ∘ τ) (fun d => e.weight d ∘ τ))
    (h₁ : Layer.Fits l b D (B.words t r 1) (fun n i => C.push (e.law (τ n) i))
      (fun d => e.weight d ∘ τ))
    (hb : BoundedCoeff l raw)
    (hf : Fixed.Stationary l b (Experiment.drift C b D p₀) Z raw)
    (hz : ∀ z : ℕ → X, Tendsto z l (𝓝 0) → (∀ᶠ s in l, h (z s) = 0) →
      let y := fun s => D.read (P.letter (z s)) - D.read (q s 0)
      let a := scale y w m
      Agree l a (values raw (fun _ => y)) (fun _ => Z ∘ z) ∧
        ∀ i : ℤ, Accurate l y a (fun j => entries (P.letter (z j))) (B.words t r i) D.sites)
    (hd : Layer.displacement D q =O[l] w)
    (hu : ∀ s, origin (t.drift (B.operator D) r s) = Layer.displacement D q s)
    (hs : let d := Layer.displacement D q
      let a := scale d w m
      Agree l a (values (t.drift (B.operator D) r) (fun _ => d)) (fun _ n => d (n+1)))
    (hn : let d := Layer.displacement D q
      let a := scale d w m
      Agree l a (values raw (fun _ => d)) (fun _ n => origin (raw (n+1)))) :
    Observations l b (Experiment.drift C b D p₀) w h Z D.read C.push raw
      (t.drift (B.operator D) r) ∧
    Path.Move.Adjacent l w (Layer.displacement D q) raw ∧
    Path.Move.Adjacent l w (Layer.displacement D q) (t.drift (B.operator D) r) := by
  obtain ⟨hp, hp'⟩ := Layer.two_readings e.before ht h₀ h₁
  have hm' : 0 < m := lt_of_lt_of_le (by decide) hm
  have ha := Path.Move.scale_bound hw.zero hd hm'
  refine ⟨⟨hb, ?_, hf, ?_⟩, hn.of_scale ha, Layer.next (read := D.read) (q := q) ha hu hs⟩
  · rw [Experiment.drift_reading C b D p₀]
    exact hp.drift hp' (Eventually.of_forall fun s => congrFun (B.drift D t r).symm s)
  · intro z hlim he
    let y := fun s => D.read (P.letter (z s)) - D.read (q s 0)
    obtain ⟨hfull, hwords⟩ := hz z hlim he
    have hsmall : Small l y w := P.small hlim he hq hw.zero (hw.pos.mono fun _ hs => hs.le)
    exact ⟨y, P.letter ∘ z, m, fun _ _ => ContinuousLinearMap.id ℝ V, fun _ _ => raw,
      hm, hsmall.displacement, Layer.mixed P hlim he hwords, full_estimate hb,
      full_prediction hfull⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
