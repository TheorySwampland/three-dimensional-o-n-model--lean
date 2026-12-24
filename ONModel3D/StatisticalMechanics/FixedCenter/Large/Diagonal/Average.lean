module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Cone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-! Averages of families of functions over one auxiliary radius. The operators
on charges and radii commute with such averages, and also the replacement of
one radius by a multiple, uniform-phase-diagram/arm/diagonal.md, lines 128–170. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type}

/-- A continuous family of functions of the radii, for each charge. -/
abbrev Path (V : Type) := (V → ℤ) → C(ℝ × (V → ℝ), ℝ)

/-- One member of a family. -/
def slice (u : ℝ) (G : Path V) : Field V := fun r =>
  ⟨fun R => G r (u, R), (G r).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The integral of a family over the unit interval. -/
def avg (G : Path V) : Field V := fun r => ⟨fun R => ∫ u in (0 : ℝ)..1, G r (u, R),
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (R : V → ℝ) u => G r (u, R))
    ((G r).continuous.comp (continuous_snd.prodMk continuous_fst)) continuous_const⟩

theorem slice_apply (u : ℝ) (G : Path V) (r : V → ℤ) (R : V → ℝ) :
    slice u G r R = G r (u, R) := rfl

theorem avg_apply (G : Path V) (r : V → ℤ) (R : V → ℝ) :
    avg G r R = ∫ u in (0 : ℝ)..1, slice u G r R := rfl

theorem intervalIntegrable_slice (G : Path V) (r : V → ℤ) (R : V → ℝ) :
    IntervalIntegrable (fun u => slice u G r R) volume 0 1 :=
  ((G r).continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem avg_add (G H : Path V) : avg (G + H) = avg G + avg H := by
  funext r
  ext R
  exact intervalIntegral.integral_add (intervalIntegrable_slice G r R)
    (intervalIntegrable_slice H r R)

theorem avg_smul (c : ℝ) (G : Path V) : avg (c • G) = c • avg G := by
  funext r
  ext R
  exact intervalIntegral.integral_const_mul _ _

theorem avg_mono {G H : Path V} {r : V → ℤ} {R : V → ℝ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, slice u G r R ≤ slice u H r R) : avg G r R ≤ avg H r R := by
  rw [avg_apply, avg_apply]
  exact intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_slice G r R)
    (intervalIntegrable_slice H r R) h

/-- An operator which commutes with averages. -/
def Averages (T : Module.End ℝ (Field V)) : Prop :=
  ∀ G : Path V, ∃ H : Path V, (∀ u, slice u H = T (slice u G)) ∧ avg H = T (avg G)

theorem Averages.add {T T' : Module.End ℝ (Field V)} (h : Averages T) (h' : Averages T') :
    Averages (T + T') := by
  intro G
  obtain ⟨H, h1, h2⟩ := h G
  obtain ⟨H', h1', h2'⟩ := h' G
  refine ⟨H + H', fun u => ?_, ?_⟩
  · rw [LinearMap.add_apply, ← h1, ← h1']
    rfl
  · rw [LinearMap.add_apply, ← h2, ← h2', avg_add]

theorem Averages.mul {T T' : Module.End ℝ (Field V)} (h : Averages T) (h' : Averages T') :
    Averages (T * T') := by
  intro G
  obtain ⟨H', h1', h2'⟩ := h' G
  obtain ⟨H, h1, h2⟩ := h H'
  exact ⟨H, fun u => by rw [h1, h1']; rfl, by rw [h2, h2']; rfl⟩

theorem Averages.smul {T : Module.End ℝ (Field V)} (h : Averages T) (c : ℝ) :
    Averages (c • T) := by
  intro G
  obtain ⟨H, h1, h2⟩ := h G
  refine ⟨c • H, fun u => ?_, ?_⟩
  · rw [LinearMap.smul_apply, ← h1]
    rfl
  · rw [LinearMap.smul_apply, ← h2, avg_smul]

theorem Averages.one : Averages (1 : Module.End ℝ (Field V)) := fun G => ⟨G, fun _ => rfl, rfl⟩

theorem Averages.zero : Averages (0 : Module.End ℝ (Field V)) := fun _ =>
  ⟨0, fun _ => rfl, funext fun _ => ContinuousMap.ext fun _ =>
    intervalIntegral.integral_zero (a := 0) (b := 1)⟩

theorem Averages.sum {ι : Type*} (S : Finset ι) {T : ι → Module.End ℝ (Field V)}
    (h : ∀ i ∈ S, Averages (T i)) : Averages (∑ i ∈ S, T i) :=
  Finset.sum_induction T Averages (fun _ _ => Averages.add) Averages.zero h

theorem Averages.shift (e : V → ℤ) : Averages (shift e) := fun G =>
  ⟨fun r => G (r + e), fun _ => rfl, rfl⟩

/-- Multiplication by a continuous function. -/
def times (φ : Field V) : Module.End ℝ (Field V) where
  toFun F := φ * F
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem times_apply (φ F : Field V) (r : V → ℤ) (R : V → ℝ) :
    times φ F r R = φ r R * F r R := rfl

theorem Averages.times (φ : Field V) : Averages (times φ) := by
  intro G
  refine ⟨fun r => ⟨fun p => φ r p.2 * G r p, ((φ r).continuous.comp continuous_snd).mul
    (G r).continuous⟩, fun _ => rfl, ?_⟩
  funext r
  ext R
  change ∫ u in (0 : ℝ)..1, φ r R * G r (u, R) = φ r R * ∫ u in (0 : ℝ)..1, G r (u, R)
  exact intervalIntegral.integral_const_mul _ _

variable [DecidableEq V]

theorem Averages.shrink (x : V) : Averages (shrink x) := by
  intro G
  have hu : Continuous fun q : (ℝ × (V → ℝ)) × ℝ => (q.1.1, update q.1.2 x q.2) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).update x continuous_snd)
  refine ⟨fun r => ⟨fun p => ∫ s in (0 : ℝ)..p.2 x, s * G r (p.1, update p.2 x s), ?_⟩,
    fun _ => rfl, ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × (V → ℝ)) s => s * G r (p.1, update p.2 x s))
      (continuous_snd.mul ((G r).continuous.comp hu)) ((continuous_apply x).comp continuous_snd)
  · funext r
    ext R
    change ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..R x, s * G r (u, update R x s) =
      ∫ s in (0 : ℝ)..R x, s * ∫ u in (0 : ℝ)..1, G r (u, update R x s)
    simp only [← intervalIntegral.integral_const_mul]
    have hv : Continuous fun q : ℝ × ℝ => (q.1, update R x q.2) :=
      continuous_fst.prodMk (continuous_const.update x continuous_snd)
    have hc : Continuous fun q : ℝ × ℝ => q.2 * G r (q.1, update R x q.2) :=
      continuous_snd.mul ((G r).continuous.comp hv)
    have h1 : IntegrableOn (fun q : ℝ × ℝ => q.2 * G r (q.1, update R x q.2))
        (Set.uIcc 0 1 ×ˢ Set.uIcc 0 (R x)) :=
      hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    exact intervalIntegral_intervalIntegral_swap (F := fun u s => s * G r (u, update R x s))
      (h1.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

theorem Averages.act (p : Word V) : Averages (act p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : Diagonal.act (MvPolynomial.C a : Word V) = a • 1 := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rw [h]
    exact Averages.one.smul a
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, act_X]
    refine hp.mul ?_
    rcases i with x | p
    · exact Averages.shrink x
    · exact Averages.shift _

/-- Multiply one radius by `u` and add a charge. -/
def freeze (x : V) (u : ℝ) (e : V → ℤ) : Field V →ₐ[ℝ] Field V where
  toFun F r := ⟨fun R => F (r + e) (update R x (R x * u)), (F (r + e)).continuous.comp
    (continuous_id.update x ((continuous_apply x).mul continuous_const))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem freeze_apply (x : V) (u : ℝ) (e : V → ℤ) (F : Field V) (r : V → ℤ) (R : V → ℝ) :
    freeze x u e F r R = F (r + e) (update R x (R x * u)) := rfl

/-- The family of all multiples of one radius, with a weight. -/
def sweep (x : V) (e : V → ℤ) (m : C(ℝ, ℝ)) (F : Field V) : Path V := fun r =>
  ⟨fun p => m p.1 * F (r + e) (update p.2 x (p.2 x * p.1)), (m.continuous.comp continuous_fst).mul
    ((F (r + e)).continuous.comp (continuous_snd.update x
      (((continuous_apply x).comp continuous_snd).mul continuous_fst)))⟩

theorem slice_sweep (x : V) (e : V → ℤ) (m : C(ℝ, ℝ)) (F : Field V) (u : ℝ) :
    slice u (sweep x e m F) = m u • freeze x u e F := rfl

/-- The weighted integral over all multiples of one radius. -/
def dilate (x : V) (e : V → ℤ) (m : C(ℝ, ℝ)) : Module.End ℝ (Field V) where
  toFun F := avg (sweep x e m F)
  map_add' F G := by
    rw [← avg_add]
    congr 1
    funext r
    ext p
    exact mul_add _ _ _
  map_smul' c F := by
    rw [RingHom.id_apply, ← avg_smul]
    congr 1
    funext r
    ext p
    exact mul_left_comm _ _ _

theorem dilate_apply (x : V) (e : V → ℤ) (m : C(ℝ, ℝ)) (F : Field V) (r : V → ℤ) (R : V → ℝ) :
    dilate x e m F r R = ∫ u in (0 : ℝ)..1, m u * F (r + e) (update R x (R x * u)) := rfl

theorem Averages.freeze (x : V) (u : ℝ) (e : V → ℤ) :
    Averages (Diagonal.freeze x u e).toLinearMap := fun G =>
  ⟨fun r => ⟨fun p => G (r + e) (p.1, update p.2 x (p.2 x * u)), (G (r + e)).continuous.comp
    (continuous_fst.prodMk (continuous_snd.update x
      (((continuous_apply x).comp continuous_snd).mul continuous_const)))⟩, fun _ => rfl, rfl⟩

theorem Averages.dilate (x : V) (e : V → ℤ) (m : C(ℝ, ℝ)) : Averages (dilate x e m) := by
  intro G
  have hu : Continuous fun q : (ℝ × (V → ℝ)) × ℝ => (q.1.1, update q.1.2 x (q.1.2 x * q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).update x
      (((continuous_apply x).comp (continuous_snd.comp continuous_fst)).mul continuous_snd))
  refine ⟨fun r => ⟨fun p => ∫ s in (0 : ℝ)..1, m s * G (r + e) (p.1, update p.2 x (p.2 x * s)),
    ?_⟩, fun _ => rfl, ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × (V → ℝ)) s => m s * G (r + e) (p.1, update p.2 x (p.2 x * s)))
      ((m.continuous.comp continuous_snd).mul ((G (r + e)).continuous.comp hu)) continuous_const
  · funext r
    ext R
    change ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, m s * G (r + e) (u, update R x (R x * s)) =
      ∫ s in (0 : ℝ)..1, m s * ∫ u in (0 : ℝ)..1, G (r + e) (u, update R x (R x * s))
    simp only [← intervalIntegral.integral_const_mul]
    have hv : Continuous fun q : ℝ × ℝ => (q.1, update R x (R x * q.2)) :=
      continuous_fst.prodMk (continuous_const.update x (continuous_const.mul continuous_snd))
    have hc : Continuous fun q : ℝ × ℝ => m q.2 * G (r + e) (q.1, update R x (R x * q.2)) :=
      (m.continuous.comp continuous_snd).mul ((G (r + e)).continuous.comp hv)
    have h1 : IntegrableOn (fun q : ℝ × ℝ => m q.2 * G (r + e) (q.1, update R x (R x * q.2)))
        (Set.uIcc 0 1 ×ˢ Set.uIcc 0 1) :=
      hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    exact intervalIntegral_intervalIntegral_swap
      (F := fun u s => m s * G (r + e) (u, update R x (R x * s)))
      (h1.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
