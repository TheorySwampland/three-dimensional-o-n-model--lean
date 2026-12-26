module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Piece

/-! Changing to the first center at the endpoint, then returning to the current
center once a common upper bound has been taken, slow/cap.md (5) and (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report Schatten

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

theorem Shift.comp {W W' V Ω : Type} [Fintype V] [DecidableEq V] {Q : V → Ω → ℝ}
    {M : Fin r → V → Prop} {e : Fin r} {u : ℝ} {E E' : W → (Ω → ℝ) → ℝ}
    (h : Shift Q M e u E E') (f : W' → W) :
    Shift Q M e u (fun t => E (f t)) (fun t => E' (f t)) := fun B hB h₃ =>
  (h B hB h₃).comp f

namespace Trial

variable (T : Trial N S K r) {ξ : Record K} {s : Finset ℕ} {I : Set ↥S}
    {e : Fin r} {θ a : ℝ} {l : ℕ}

/-- A common bound with the center at the start. -/
def Frozen (ξ : Record K) (s : Finset ℕ) (l : ℕ) (e : Fin r) (I : Set ↥S) (θ a : ℝ) : Prop :=
  ∀ B, T.Current ξ s (fun _ => T.Z (T.E l ξ) e I B) (a * factor e θ B) ∧
    T.Cost ξ s (fun _ => T.Z (T.E l ξ) e I B) (a * factor e θ B)

/-- Bounds at the full degree with the moving center. -/
def Moving (ξ : Record K) (s : Finset ℕ) (e : Fin r) (I : Set ↥S) (a : ℝ) : Prop :=
  T.Current ξ s (fun k => T.Z (T.E k ξ) e I univ) a ∧
  T.Cost ξ s (fun k => T.Z (T.E (k+1) ξ) e I univ) a

theorem moving (ha : 0 ≤ a) (hu : 0 ≤ θ) (hf : T.Frozen ξ s l e I θ a)
    (h : Shift T.Q (T.position e I) e θ (fun _ : ↥s => T.E l ξ) (fun t => T.E t ξ))
    (h' : Shift T.Q (T.position e I) e θ (fun _ : ↥s => T.E l ξ) (fun t => T.E (t.val+1) ξ)) :
    T.Moving ξ s e I (2^r * a * θ) := by
  have g (B) := mul_nonneg ha (factor_nonneg e hu B)
  have k := translate (A := T.A) (L := T.L) (R := T.R) (p := T.p) (family := single)
    (T.live_weight ξ s) hu ha h
    (fun B => (T.current_iff (g B) (fun _ _ => T.tame_Z _ _ _ _)).mp (hf B).1) univ
  have k' := translate (A := T.A) (L := T.L) (R := T.R) (p := T.p) (family := (· = univ))
    (T.lost_weight ξ s) hu ha h'
    (fun B => (T.cost_iff (g B) (fun _ _ => T.tame_Z _ _ _ _)).mp (hf B).2) univ
  have he : factor e θ univ = θ := ite_eq_left (mem_univ _)
  rw [he] at k k'
  refine ⟨(T.current_iff (by positivity) (fun _ _ => T.tame_Z _ _ _ _)).mpr k,
    (T.cost_iff (by positivity) (fun _ _ => T.tame_Z _ _ _ _)).mpr k'⟩

/-- Static scale and the factor from the subsets of all slots. -/
def baseSize (r : ℕ) : ℝ := (r:ℝ) ^ (0.37 * (r:ℝ))

theorem baseSize_nonneg (r : ℕ) : 0 ≤ baseSize r := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem end_bound {k : ℕ} (hg : T.Good k ξ) (hb : T.BoundAt k ξ) (e : Fin r) (t : ℤ)
    {u : ℝ} (hu : 1/T.R ≤ u) (hv : u ≤ 1) (hθ : u ^ (1/50 : ℝ) ≤ θ)
    (h : Shift T.Q (T.position e (band S t u T.R)) e θ (fun _ : Unit => T.E k ξ)
      (fun _ => T.E l ξ)) (B : Finset (Fin r)) :
    Schatten.norm (7/2) (T.gramAt k ξ (T.Z (T.E l ξ) e (band S t u T.R) B)) ^
      (1/2 : ℝ) ≤ 2^r * baseSize r * factor e θ B := by
  have hu₀ : 0 ≤ u := (by positivity : (0:ℝ) ≤ 1 / T.R).trans hu
  have hθ₀ := (Real.rpow_nonneg hu₀ (1/50)).trans hθ
  have ha := baseSize_nonneg r
  let D := band S t u T.R
  have h₁ (B) : T.Current ξ {k} (fun _ => T.Z (T.E k ξ) e D B)
      (baseSize r * factor e θ B) := by
    refine T.single_bound (T.tame_Z _ _ _ _) ((hb k le_rfl k.le_succ ξ (Same.refl _ _) hg e t u
      hu hv B).trans ?_)
    exact mul_le_mul_of_nonneg_left (by unfold factor; split_ifs <;> first | exact le_rfl | exact hθ) ha
  have h₂ := translate (A := T.A) (L := T.L) (R := T.R) (p := T.p) (family := single)
    (T.live_weight ξ {k}) hθ₀ ha (h.comp fun _ => ())
    (fun C => (T.current_iff (mul_nonneg ha (factor_nonneg _ hθ₀ _))
      (fun _ _ => T.tame_Z _ _ _ _)).mp (h₁ C)) B
  have hc := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^r) ha) (factor_nonneg e hθ₀ B)
  exact T.current_bound (T.tame_Z _ _ _ _) hc
    ((T.current_iff hc (fun _ _ => T.tame_Z _ _ _ _)).mpr h₂)

/-- A single report at which the center jumps. Even though the static inequality is
used at the parent, the lost table is centered at the child. -/
theorem moving_single {k : ℕ} (hg : T.Good k ξ) (hb : T.BoundAt k ξ) (hg' : T.Good (k+1) ξ)
    (e : Fin r) (t : ℤ) {u : ℝ} (hu : 1/T.R ≤ u) (hv : u ≤ 1) :
    T.Moving ξ {k} e (band S t u T.R) (3 * baseSize r * u ^ (1/50 : ℝ)) := by
  have hu₀ : 0 ≤ u := (by positivity : (0:ℝ) ≤ 1 / T.R).trans hu
  have ha := baseSize_nonneg r
  let D := band S t u T.R
  have h₁ (j : ℕ) (hj : k ≤ j) (hj' : j ≤ k+1) (hg : T.Good j ξ) :
      Schatten.norm (7/2) (T.gramAt k ξ (T.Z (T.E j ξ) e D univ)) ^ (1/2 : ℝ) ≤
        baseSize r * u ^ (1/50 : ℝ) := by
    simpa only [factor,mem_univ,ite_true,baseSize,D] using hb j hj hj' ξ (Same.refl _ _) hg e t u hu hv univ
  have he : baseSize r * u ^ (1/50 : ℝ) ≤ 3 * baseSize r * u ^ (1/50 : ℝ) := by
    gcongr
    exact le_mul_of_one_le_left ha (by norm_num)
  constructor
  · have h := T.single_bound (T.tame_Z _ _ _ _) ((h₁ k le_rfl k.le_succ hg).trans he)
    obtain ⟨C,hC,hc,le⟩ := h
    refine ⟨C,hC,hc,fun j hj => ?_⟩
    rw [mem_singleton.mp hj]
    exact le k (mem_singleton_self _)
  rw [Cost,sum_singleton]
  have h₂ := h₁ (k+1) k.le_succ le_rfl hg'
  rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff] at h₂
  refine (norm_mono (by norm_num) (frame_pos T.reg (T.loss_int k) (T.loss_pos k)
    (T.tame_Z _ _ _ _) (k+1) ξ) (T.static_cost k (T.tame_Z _ _ _ _) ξ)).trans ?_
  rw [Schatten.norm_smul (by norm_num),abs_of_pos (by norm_num)]
  exact (mul_le_mul_of_nonneg_left h₂.2 (by norm_num : (0:ℝ) ≤ 8)).trans (by
    nlinarith [sq_nonneg (baseSize r * u ^ (1/50 : ℝ))])

end Trial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
