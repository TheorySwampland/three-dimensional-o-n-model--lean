module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Reading

/-! Sample rates can tend to zero. On a visit converging to a fixed law
one may instead charge the very same primitive at a fixed positive rate.
Its unnormalized price then vanishes on each fixed wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Critical Filter NonGaussian Set Real
open Stress.Fixed Stress.Fixed.Construction.Mesh
open Peak Peak.Curvature
open Selection.Speed
open scoped Topology

variable {g : Control} {ν : Grid.Law} {Y : ℝ → FieldLaw 2} {O F U : Set (FieldLaw 2)}
    {V : ℝ → Fin 3 → Observable} {b : ℝ → ℝ} {t₀ β T K r : ℝ}
    {A : ℝ → ℝ → ℝ → Observable} {f : FieldLaw 2 → ℝ} {E : Correction Y F U f b t₀}

theorem Family.sample (h : Family g ν Y O V b t₀ β T A) (hu : U ⊆ O) (hβ : E.β = β)
    {x : Sample} (hx : Sample.Valid E x) (hd : max T (g.span/g.c) ≤ x.depth) (hr : x.ν ≤ g.c) :
    Primitive ν (V x.j) (exp x.j) (atStep E x) g.c g.cost x.ν
      (Sample.size E x) (A x.L x.R x.j) := by
  have hL : T ≤ x.L := (max_le_iff.mp hd).1.trans (min_le_left ..)
  obtain ⟨hl,hu'⟩ := le_min_iff.mp (le_min_iff.mp (max_le_iff.mp hd).2).2
  rw [atStep,Sample.size,hβ]
  exact h.primitive _ _ hL (fun s hs => hu (hx.2.2.2.2 s hs)) _ hl
    (hu'.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _)) _ ⟨hx.1.1,hr⟩

theorem Family.eventually_sample (h : Family g ν Y O V b t₀ β T A) (hu : U ⊆ O) (hβ : E.β = β)
    {x : ℕ → Sample} (hx : ∀ i, Sample.Valid E (x i))
    (hd : Tendsto (Sample.depth ∘ x) atTop atTop) (hr : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Primitive ν (V (x i).j) (exp (x i).j) (atStep E (x i)) g.c g.cost (x i).ν
      (Sample.size E (x i)) (A (x i).L (x i).R (x i).j) := by
  filter_upwards [hd.eventually_ge_atTop (max T (g.span/g.c)),
    hr.eventually (ge_mem_nhds g.rate)] with i hi hi'
  exact h.sample hu hβ (hx i) hi hi'

theorem amplitude_vanish (s : Signal Y F b t₀ K) (hs : FixedShift Y F)
    (hβ : 0 < β) (hrate : 0 < r) {t : ℕ → ℕ} {L R : ℕ → ℝ} {P : FieldLaw 2}
    (hP : P ∈ F) (ht : Tendsto (fun i => (t i : ℝ)) atTop atTop)
    (hl : Tendsto (fun i => (t i : ℝ)-L i) atTop atTop)
    (hr : Tendsto (fun i => R i-(t i : ℝ)) atTop atTop)
    (hY : Tendsto (fun i => Y (t i)) atTop (𝓝 P)) :
    Tendsto (fun i => amplitude b t₀ β r (L i) (R i) (t i)) atTop (𝓝 0) := by
  have ht' : Tendsto t atTop atTop := tendsto_natCast_atTop_iff.mp ht
  have he := tendsto_exponential hrate s.nonneg s.bound (t := fun i => t i)
    (s.shift hs t P hP ht' hY)
  have hd : Tendsto (fun i => min ((t i : ℝ)-L i) (R i-(t i : ℝ))) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hl.eventually_ge_atTop a,hr.eventually_ge_atTop a] with i ha hb
    exact le_min ha hb
  have h₁ : Tendsto (fun i => error β (t i)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hβ).comp ht)
  have h₂ : Tendsto (fun i => boundary r (L i) (R i) (t i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,boundary,neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop hrate)
  have hv := he.add (h₁.add h₂)
  rw [add_zero,add_zero] at hv
  exact hv

theorem Family.vanish (h : Family g ν Y O V b t₀ β T A) (s : Signal Y F b t₀ K)
    (hs : FixedShift Y F) {t : ℕ → ℕ} {L R : ℕ → ℝ} {P : FieldLaw 2} (hP : P ∈ F)
    (hL : Tendsto L atTop atTop) (hO : ∀ᶠ i in atTop, ∀ z ∈ Icc (L i) (R i), Y z ∈ O)
    (hl : Tendsto (fun i => (t i : ℝ)-L i) atTop atTop)
    (hr : Tendsto (fun i => R i-(t i : ℝ)) atTop atTop)
    (hY : Tendsto (fun i => Y (t i)) atTop (𝓝 P)) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun i => prediction (A (L i) (R i) (t i)) ⌊u*exp (t i)⌋₊) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (t i : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ hi => sub_nonneg.mp hi) hL
  have hM := (tendsto_scale h.power ht hl hr).const_mul_atTop g.rate
  have ha := amplitude_vanish s hs h.power g.rate hP ht hl hr hY
  have he := ((ha.const_mul g.cost).mul_const (u^3)⁻¹).mul_const (max (u^g.c) (u^(-g.c)))
  rw [mul_zero,zero_mul,zero_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => prediction_nonneg ..) ?_
  filter_upwards [hL.eventually_ge_atTop T,hO,hl.eventually_ge_atTop (g.span/g.c),
    hr.eventually_ge_atTop (g.span/g.c),hM.eventually_ge_atTop |log u|] with i h₀ ho h₁ h₂ h₃
  exact (h.primitive _ _ h₀ ho _ h₁ h₂ _ ⟨g.rate,le_rfl⟩).price u
    ⟨(le_log_iff_exp_le hu).mp (abs_le.mp h₃).1,(log_le_iff_le_exp hu).mp (abs_le.mp h₃).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
