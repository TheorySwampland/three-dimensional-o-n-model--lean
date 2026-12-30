module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Contact

/-! Both stationary tests survive a bounded correction. On a finite arc
the drift vanishes below its first active degree. At a stationary letter
the two actual readings agree to every power of the comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Finset Meet Selection.Path Selection.Path.Series
open Move Residue
open scoped Topology

variable {X : Type} {V H Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H]
    {l : Filter ℕ} {w a : ℕ → ℝ} {y : ℕ → X} {z : ℕ → V}
    {p : Family ℕ X V} {u : Family ℕ X X} {B : Family ℕ X (X →L[ℝ] V)}

private theorem agreement {cut : ℕ → ℕ → V →L[ℝ] V}
    {layer : ℕ → ℕ → Family ℕ X V} (ha : PositiveScale l a)
    (hy : ∀ᶠ n in l, ‖y n‖ ≤ a n)
    (he : Estimate l a p z cut layer) (hp : Prediction l y a z cut layer) :
    Agree l a (values p (fun _ => y)) (fun _ => z) := by
  have hb : y =O[l] a := IsBigO.of_norm_eventuallyLE hy
  have ht := hb.trans_tendsto ha.zero
  have h := he.depth_bounds ha
  intro N
  have hext : ∀ᶠ C in atTop, ∀ i ∈ range (N+1),
      (fun n => restrict (cut C) p n i - p n i) =O[l] fun n => a n ^ N :=
    (eventually_all_finset _).mpr fun i _ => h.exterior i N
  obtain ⟨C,hz,hc⟩ := ((h.stationary N).and hext).exists
  obtain ⟨j,hj,hin⟩ := h.interior (hp.substitution ha) ht
    (hy.and (ha.zero.eventually_le_const zero_lt_one)) C N N
  have h₁ := apply_bound (h.continuous C) (Move.lower he.bounded hb ha.zero hj (Nat.le_succ N))
  simp only [one_mul,map_sub] at h₁
  have h₂ := jet_of_coeff (p := restrict (cut C) p) (q := p) ht hc
  have h₃ : (fun n => jet p N y n - z n) =O[l] fun n => a n ^ N := by
    refine (((hin.sub h₁).add hz).sub h₂).congr_left fun n => ?_
    rw [sub_sub_sub_cancel_left, sub_add_sub_cancel, jet_restrict, sub_sub_sub_cancel_left]
  filter_upwards [eventually_ge_atTop N] with m hm
  exact ((Move.lower he.bounded hb ha.zero hm (Nat.le_succ N)).add h₃).congr_left
    fun _ => sub_add_sub_cancel _ _ _

variable {h : X → H} {Z : X → V} {r : Λ → X} {s : Λ → Λ}

private theorem drift_action {q : ℕ → Λ} (hB : BoundedCoeff l B) (hu : BoundedCoeff l u)
    (hm : Mixed l y a r s q u) (hy : Tendsto y l (𝓝 0))
    (ha : Tendsto a l (𝓝 0)) (hb : y =O[l] a) :
    Agree l a (values (Series.apply B u) (fun _ => y)) 0 := by
  refine (values_action hB hu ha (y := fun _ => y) (Eventually.of_forall fun _ => hb)).trans ?_
  intro N
  filter_upwards [hm.high N] with m hN
  have hi := apply_bound (hB.jet_le hy m) hN
  simp only [one_mul] at hi
  exact hi.congr_left fun _ => (sub_zero _).symm

theorem corrected_positive (hw : PositiveScale l w) (hu : BoundedCoeff l u)
    (hB : BoundedCoeff l B) (hs : StationaryReadings l h Z w r s p u) :
    StationaryReadings l h Z w r s (adjust p B u) u := by
  intro x hx hz
  obtain ⟨y,q,M,cut,layer,hM,hy,hm,he,hp⟩ := hs x hx hz
  have hsmall : Small l y w := ⟨hy,hw.zero,hw.pos.mono fun _ h => h.le⟩
  have ha := hsmall.positive hw.pos (show 0 < M by omega)
  have hb : ∀ᶠ n in l, ‖y n‖ ≤ scale y w M n :=
    hsmall.nonneg.mono fun _ h => le_add_of_nonneg_right (pow_nonneg h _)
  have hv := agreement ha hb he hp
  have hc := drift_action hB hu hm hy ha.zero (IsBigO.of_norm_eventuallyLE hb)
  have hr : Agree l (scale y w M) (values (adjust p B u) (fun _ => y)) (fun _ => Z ∘ x) := by
    rw [adjust,values_add]
    simpa only [add_zero] using hv.add hc
  exact ⟨y,q,M,fun _ _ => ContinuousLinearMap.id ℝ V,fun _ _ => adjust p B u,hM,hy,hm,
    full_estimate (adjust_bounded he.bounded hB hu),full_prediction hr⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ X]
    {b : Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}

theorem corrected_observations (hw : PositiveScale l w) (hu : BoundedCoeff l u)
    (hB : BoundedCoeff l B) (hs : Observations l b F w h Z r s p u) :
    Observations l b F w h Z r s (adjust p B u) u := by
  have hq := adjust_bounded hs.bounded hB hu
  refine ⟨hq,hs.drift,?_,corrected_positive hw hu hB hs.positive⟩
  intro c v hv hv₀ α hα hr m hm
  obtain ⟨t,ht,hp⟩ := hs.finite c v hv hv₀ α hα hr m hm
  have h₀ : v 0 = 0 := by
    ext
    rw [hv.coeff_zero, hv₀]
    rfl
  have hn := hw.pos.mono fun _ h => h.le
  have hc := (Modulo.iff_multiple hn).mp (adjust_modulo p u hB)
  refine ⟨t,ht,fun k hk => ?_⟩
  have he := Restriction.pull_zero hc hw.zero hn (Restriction.bounded_fixed v) (fun _ => h₀)
    (Series.bounded_sub hq hs.bounded) hu (m := k) (fun i hi =>
      hs.drift.along hα hr hv hv₀ i (fun j => by
        rw [hm j i (hi.trans_lt hk), map_zero, Finsupp.zero_apply, Complex.ofReal_zero]))
  change Tendsto (fun n => Restriction.pull (fun j => adjust p B u j - p j)
    (fun _ => v) n k) _ _ at he
  simp only [Restriction.pull_sub] at he
  simpa only [sub_add_cancel,zero_add] using he.add (hp k hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
