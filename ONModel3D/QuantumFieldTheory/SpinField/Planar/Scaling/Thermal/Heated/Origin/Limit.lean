module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Kernel

/-! The unmarked word along a contraction. Its initial value bounds
the limiting constant from below, and the same critical Wick estimate
bounds all contraction scales. This argument does not identify a law
at zero dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian Set
open QFTInfra.Foundation (Point Config)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t r R Δ e d C : ℝ} {P Q : FieldLaw 2} {n : ℕ} {X : Config 2 n}

def inward (X : Config 2 n) (z : Point 2) (r : ℝ) : Config 2 n :=
  fun j => z + r • (X j - z)

theorem distance (X : Config 2 n) (z : Point 2) (hr : 0 ≤ r) (i j : Fin n) :
    dist (inward X z r i) (inward X z r j) = r * dist (X i) (X j) := by
  rw [inward,inward,dist_add_left,dist_smul₀,dist_sub_right,Real.norm_of_nonneg hr]

theorem injective (hX : Function.Injective X) (z : Point 2) (hr : 0 < r) :
    Function.Injective (inward X z r) := fun _ _ he =>
  hX (sub_left_inj.mp (smul_right_injective _ hr.ne' (add_left_cancel he)))

def reading (P : FieldLaw 2) (Δ : ℝ) (l : Fin n → Bool) (X : Config 2 n)
    (z : Point 2) (r : ℝ) : ℝ :=
  r ^ (Δ*n) * Sign.cosine P l (inward X z r)

theorem original (P : FieldLaw 2) (Δ : ℝ) (l : Fin n → Bool) (X : Config 2 n)
    (z : Point 2) : reading P Δ l X z 1 = Sign.cosine P l X := by
  have he : inward X z 1 = X := by funext j; simp [inward]
  simp [reading,he]

theorem antitone (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (l : Fin n → Bool) (hX : Function.Injective X) (z : Point 2) :
    AntitoneOn (reading P Δ l X z) (Ioi 0) := by
  intro r hr R hR hrR
  change 0 < r at hr
  change 0 < R at hR
  have hs := div_pos hr hR
  have hi := injective hX z hR
  have hh := contract hf hν hS hp hb hd h ht l hi hs ((div_le_one hR).mpr hrR)
  have hi' : Function.Injective ((r/R) • inward X z R) := fun _ _ he =>
    hi (smul_right_injective _ hs.ne' he)
  have he : (fun j => (z - (r/R) • z) + ((r/R) • inward X z R) j) = inward X z r := by
    funext j
    simp only [inward,Pi.smul_apply,smul_add,smul_smul,div_mul_cancel₀ _ hR.ne',
      ← add_assoc,sub_add_cancel]
  have hv := translation hν hS hp h (hb.tendsto_T hν hp) ht.le l hi' (z - (r/R) • z)
  rw [he] at hv
  unfold reading
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hR.le (Δ*n))).trans_eq ?_
  rw [← mul_assoc,← Real.mul_rpow hR.le hs.le,mul_div_cancel₀ _ hR.ne',hv]

theorem upper (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t) (hC : 0 ≤ C) (hc : PairCost P Δ C)
    (l : Fin n → Bool) (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j)) (hd : d ∈ Ioc (0:ℝ) 1)
    (z : Point 2) (hr : r ∈ Ioc (0:ℝ) 1) :
    reading P Δ l X z r ≤ 2^n * Component.wickCost n C / d ^ (Δ*n) := by
  have he := Sign.upper hν hS hp h hT ht hC hc l (inward X z r)
    (show r*d ∈ Ioc (0:ℝ) 1 from
      ⟨mul_pos hr.1 hd.1,(mul_le_of_le_one_right hr.1.le hd.2).trans hr.2⟩)
    (fun i j hij => (mul_le_mul_of_nonneg_left (hsep i j hij) hr.1.le).trans_eq
      (distance X z hr.1.le i j).symm)
  rw [Real.mul_rpow hr.1.le hd.1.le,mul_comm _ (d ^ _),mul_assoc] at he
  exact (le_div_iff₀' (Real.rpow_pos_of_pos hd.1 _)).mpr he

/-- A single constant controls the unmarked endpoint for each fixed
word. The lower bound uses the original placement at scale one. -/
theorem constant (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (hC : 0 ≤ C) (hc : PairCost P Δ C) (l : Fin n → Bool)
    (hsep : ∀ i j, i ≠ j → d ≤ dist (X i) (X j)) (hD : d ∈ Ioc (0:ℝ) 1)
    (z : Point 2) {r : ℕ → ℝ} (hr : ∀ j, r j ∈ Ioc (0:ℝ) 1) (hm : Antitone r) :
    ∃ Z : ℝ, Sign.cosine P l X ≤ Z ∧ Z ≤ 2^n * Component.wickCost n C / d ^ (Δ*n) ∧
      Tendsto (fun j => reading P Δ l X z (r j)) atTop (𝓝 Z) := by
  have hi : Function.Injective X := by
    intro i j hij
    by_contra hn
    exact (hD.1.trans_le (hsep i j hn)).ne' (dist_eq_zero.mpr hij)
  have ha := antitone hf hν hS hp hb hd h ht l hi z
  have hmono : Monotone (fun j => reading P Δ l X z (r j)) :=
    fun i j hij => ha (hr j).1 (hr i).1 (hm hij)
  have hu (j : ℕ) := upper hν hS hp h (hb.tendsto_T hν hp) ht.le hC hc l hsep hD z (hr j)
  have hl := tendsto_atTop_ciSup hmono ⟨_,Set.forall_mem_range.mpr hu⟩
  refine ⟨_,ge_of_tendsto hl ?_,le_of_tendsto hl (Eventually.of_forall hu),hl⟩
  filter_upwards with j
  rw [← original P Δ l X z]
  exact ha (hr j).1 zero_lt_one (hr j).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
