module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Quotient
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest.Color.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Restrict

/-! The critical forest bound for words with fixed bonds. A fixed bond is
one more thermal label, so only the magnetic sites must be separated for
the pointwise bound. The spacing of all fixed labels enters when the other
thermal positions are summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation Finset
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open NonGaussian.Threshold (boxDensity boxDensity_pos)
open Equator.Rigid (factor)
open Exterior (insertion continuous_insertion)
open Exterior.Forest (Envelope Spaced Pinned pinnedSites colour)
open Dose.Forest (gap)
open Dose.Cumulant (corrected corrected_map continuous_corrected)
open Dose.Prediction (leg continuous_leg)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {M R K n q m k : ℕ}

/-- The summed labels and the first q fixed ones are thermal. -/
def hot (n q m : ℕ) : Fin n ⊕ Fin (q+m) → Prop := Sum.elim (fun _ => True) fun j => j.val < q

instance : DecidablePred (hot n q m)
  | .inl _ => isTrue trivial
  | .inr j => inferInstanceAs (Decidable (j.val < q))

private def tones (n q : ℕ) (c : Fin m → Fin 2) : Fin n ⊕ Fin (q+m) → Fin 2 :=
  Sum.elim (fun _ => 0) (Fin.append (fun _ => 0) c)

private theorem colour_pinned (x : Fin n → LatticeBond) (z : Fin q → LatticeBond)
    (y : Fin m → LatticeBond) (c : Fin m → Fin 2) (σ : SpinConfiguration 2) :
    colour ν T M R K (Sum.elim x (Fin.append z y)) (hot n q m) (tones n q c) univ σ =
      corrected ν T M R K (Sum.elim x z) univ σ * ∏ i, leg ν R true (c i) (y i) σ := by
  let φ : Fin n ⊕ Fin q ↪ Fin n ⊕ Fin (q+m) :=
    (Function.Embedding.refl _).sumMap (Fin.castAddEmb m)
  have hf : (univ : Finset (Fin n ⊕ Fin (q+m))).filter (hot n q m) = univ.map φ := by
    ext i
    rcases i with i | i
    · exact ⟨fun _ => mem_map.mpr ⟨Sum.inl i,mem_univ _,rfl⟩,
        fun _ => mem_filter.mpr ⟨mem_univ _,trivial⟩⟩
    constructor
    · intro h
      exact mem_map.mpr ⟨Sum.inr ⟨i,(mem_filter.mp h).2⟩,mem_univ _,congrArg Sum.inr (Fin.ext rfl)⟩
    intro h
    obtain ⟨a,_,ha⟩ := mem_map.mp h
    rcases a with a | a
    · exact (Sum.inl_ne_inr ha).elim
    have hi : a.castAdd m = i := Sum.inr.inj ha
    exact mem_filter.mpr ⟨mem_univ _,hi ▸ a.isLt⟩
  have hx : Sum.elim x (Fin.append z y) ∘ φ = Sum.elim x z := by
    funext i
    rcases i with i | i
    · rfl
    exact Fin.append_left z y i
  rw [colour,hf,corrected_map,hx,Fintype.prod_sum_type,Fin.prod_univ_add]
  refine congrArg (_ * ·) ?_
  have h₁ : (∏ i : Fin n, if hot n q m (Sum.inl i) then (1:ℝ) else
      leg ν R true (tones n q c (Sum.inl i)) (Sum.elim x (Fin.append z y) (Sum.inl i)) σ) = 1 :=
    prod_eq_one fun i _ => ite_eq_left trivial
  have h₂ : (∏ i : Fin q, if hot n q m (Sum.inr (i.castAdd m)) then (1:ℝ) else
      leg ν R true (tones n q c (Sum.inr (i.castAdd m)))
        (Sum.elim x (Fin.append z y) (Sum.inr (i.castAdd m))) σ) = 1 :=
    prod_eq_one fun i _ => ite_eq_left i.isLt
  rw [h₁,h₂,one_mul,one_mul]
  refine prod_congr rfl fun i _ => ?_
  have hn : ¬ hot n q m (Sum.inr (i.natAdd q)) := by
    change ¬ q + i.val < q
    omega
  rw [ite_eq_right hn]
  simp only [tones,Sum.elim_inr,Fin.append_right]

private theorem combine (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) {A C : ℝ}
    {X : Config 2 (k+k)} (hx : ∀ i, Collision.cell (reciprocal R hR) (X i) ∈ box R)
    (hA : 0 < A) (hp : factor ν S p R hR * boxDensity ν R ≤ A)
    (x : Fin n → LatticeBond) (z : Fin q → LatticeBond)
    (h : ∀ c, Envelope R 12 (11/4) C (Sum.elim x (Fin.append z (pinnedSites R hR X)))
      (∫ σ, colour ν T M R 12 (Sum.elim x (Fin.append z (pinnedSites R hR X)))
        (hot n q (k+k)) (tones n q c) univ σ ∂ν.toMeasure)) :
    Envelope R 12 (11/4) (2*(1+A)*C) (Sum.elim x (Fin.append z (pinnedSites R hR X)))
      (pinned ν T M R 12 z (insertion ν S p R hR X) x) := by
  let y := pinnedSites R hR X
  let f (c : Fin (k+k) → Fin 2) := ∫ σ, colour ν T M R 12 (Sum.elim x (Fin.append z y))
    (hot n q (k+k)) (tones n q c) univ σ ∂ν.toMeasure
  obtain ⟨d,hd,he⟩ := Exterior.Forest.Color.normalized hν S p hR X hx
  have hi (c) : Integrable (fun σ => colour ν T M R 12 (Sum.elim x (Fin.append z y))
      (hot n q (k+k)) (tones n q c) univ σ) ν.toMeasure := by
    simp_rw [colour_pinned]
    exact ((continuous_corrected ν T M R 12 _ univ).mul (continuous_finsetProd _ fun i _ =>
      continuous_leg ν R true (c i) (y i))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : pinned ν T M R 12 z (insertion ν S p R hR X) x = ∑ c, d c * f c := by
    have hw' (σ : SpinConfiguration 2) :
        corrected ν T M R 12 (Sum.elim x z) univ σ * insertion ν S p R hR X σ =
        ∑ c, d c * colour ν T M R 12 (Sum.elim x (Fin.append z y)) (hot n q (k+k))
          (tones n q c) univ σ := by
      rw [he,mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [colour_pinned,mul_left_comm]
      rfl
    rw [pinned]
    simp_rw [hw']
    rw [integral_finsetSum _ fun c _ => (hi c).const_mul _]
    exact sum_congr rfl fun c _ => integral_const_mul _ _
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun c => |f c|) univ_nonempty
  apply (h i).scale _ (by positivity)
  rw [hw]
  have hf : 0 ≤ factor ν S p R hR := sq_nonneg _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => A^k * |f i|) (fun c hc => ?_)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul ((hd c).trans (pow_le_pow_left₀
      (mul_nonneg hf (boxDensity_pos hν hR).le) hp k)) (hm c hc) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,← mul_assoc,card_univ,Fintype.card_fun,Fintype.card_sum]
  simp only [Fintype.card_fin]
  rw [Nat.cast_pow,Nat.cast_ofNat,mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (abs_nonneg _)
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (pow_le_pow_left₀ hA.le (le_add_of_nonneg_left zero_le_one) k).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hA.le) (by omega))

/-- One constant for all large meshes and all spaced fixed labels. -/
theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) {k₀ : ℕ} {C d : ℝ} (hc : 0 < C)
    (hf : Dose.Transport.Flow ν k₀ C) (M q k : ℕ) (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ R : ℕ in atTop, ∀ (hR : 0 < R) (z : Fin q → LatticeBond)
      (X : Config 2 (k+k)), Spaced R d (Fin.append z (pinnedSites R hR X)) →
      ∀ n : ℕ, Pinned M R 12 (11/4) A (Fin.append z (pinnedSites R hR X))
        (pinned ν (Unit.T ν) M R 12 z (insertion ν S p R hR X) (n := n)) := by
  obtain ⟨B,hB,hw⟩ := Exterior.Forest.calibrated hν hS hp hb hc hf M hd hd'
  obtain ⟨_,A,_,hA,ha⟩ := Equator.Rigid.calibration hν hS hp
  have ha' := ha (fun R => R+1) (fun R => Nat.succ_pos R) (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha'
  refine ⟨2*(1+A)*B,by positivity,?_⟩
  filter_upwards [hw,eventually_ge_atTop (N+1)] with R hbound hR' hR z X hsep n x _
  obtain ⟨r,rfl⟩ : ∃ r, R = r+1 := ⟨R-1,by omega⟩
  refine combine hν hR (fun i => ?_) hA (hN r (by omega)).2 x z fun c => hbound _ _ _ ?_
  · have h := hsep.1 (i.natAdd q)
    rw [Fin.append_right] at h
    exact h
  rintro (i | i) (l | l) hi hl hil
  · exact (hi trivial).elim
  · exact (hi trivial).elim
  · exact (hl trivial).elim
  exact (hsep.2 i l fun e => hil (congrArg Sum.inr e)).trans
    (le_add_of_nonneg_left zero_le_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
